(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 a8626ac135e534af70d54919e18c39b5 *)
(* unit-d            (ASan deflate() G2, the GZIP_STATE stage;           /       ): [gzr_stg], ST_GZR for
   DeflTopA.dparts_at: D_GZ at status 57 with a gzip record (gzhead = G <> 0), against stg_gz gzh under DeflPreA.P_GZRA,
   to D_EXB with Q_HDRA, composed from DGzA_1's gz57_pre / crc0_call (and gzb_blkR here: DGzA_1.gzb_blk with s1 / s10 in
   its post), the record blocks R1 .. R5 (DGzA_4 .. DGzA_7) and the model's record state (D6U/Defl6x_1.gzx_st, and
   Defl6x_T0's SI facts for the post). On DGzA_1's kit and the record head (                     ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_1 Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_8 () := KReplay.lz_vm "#%0IC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF!szi!ty+5FRMSD!syp4SPL!sxq7SPLD176!z625Logic2eq00C8!z-UPropExec4getrK!{\D!|q>1Z!|j/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t/Y8DSLayout6p_strm!uz@1!tO=add!sC=div!sC=po!uN=2leC!#3oq:ds_pending!tb=mul!tFs>ds_lit_bufsize!{P83and00!tHs9ds_gzhea!wh=2lt!#6op<region_facts!zXb8p_window!v7ww_size!|Jeprev!sle!wk$!u\r<ds_hash!u_g=p!|J'_bu!#5%Y8Z!uf'zp_out!zS<6of_natC!#?r;lengthI!#4`>!|[t:cs_out_rev!t%s7ds_strm!xotcs_avail!w4$!wza5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#?89x00I!v$U4LibA5ExecF7mstepsF!#F$h6Segs6a8s6a_segs!#@|_mkst!tcn7s6a_rom!syhDGzA_16gzb_st!#K+;4bool00!zjY9!#Ai$Tac6reg_inK!t5<list!#C_3!sF31K!tuA2!#<$p5dsh_K!#Juq6dka_fr!txq9dsh_flush!t|whiC;!s|a7!#4a$A:HIGHMEM_LO!yhY7BitsLib2BR!#QMqFd!swrRZ!#A[w!#B]w7ds!#Am$!s~vhead!x[Y6MemRel5cells!~Y<3na!#3@>!sE$1!#;mqge!#=Tb;zsl_scalars!sqb9zsl!#<P$!{$g!x-$BlkApi6a:zsl_outA!#XXh!|+,6RZmisc!s{q3CST!uyt5rod6a!{#`9!s7$_ou!#O@q3GDo!tg`6mappedC!#R_7notK!#bZB2!#7l`6BR!#G/]!#Lx&;d!|Yd!sq':dsl_arrays!#38e9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!zQg4DS6a<ds6a!#Zn'!zU_4cell!tfl@!tf/_buf!#GdhKitDA!uj%!#Zp$!#e]hRtCellsA9rt_c!s0$!#BZcShadowA4shz!#I>V3D6S3DS68ds6!yH%!#:M`8z!z8'!uOj3shz!src6StackA8stk_!vF$!x:b5AUB218Ck6aStmt<ck_tabs!t&h!#Hq14rwin!#9Op8!#8f$_iC4!#[W%9micromega;ZifyClasses;rew_iff_rev!#9;2Peano2lt!siB5mkrelI!#CD?0!#]-24Znat5Nat2Z6inj_lt!#m$72eq01I!tN5:ZM!tY,!sw$!vP$!#vj=!#Q5$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#VPA1!sxA=!sx0C!xo<4find!#dl;3fs!#e1,5Lists7ListDef3n!#e,-!tr3prod0!#7{Z@!#Fe,_free3ZRFK!t:A1!u;=snd!#vz@;bv_unsigned!#5Zq!#oJ%s_amem!#WSj8amem_rngK!wb:6Forall02I!#@|X!#^\$8sidecond!#_LZ!sn+c_deno!#GuY!#`:+3mkE!xU=app!t/c6NoVals!smc2F!#buc3F0'K!x'i5!snY!$#<,4expr0:!snj3!snj2!snj1!w-j1K!$7S?5Instr;branch_!sX&!tHi3!sn`6!#4Q$!t\[!vn4;!#Cyg!#Gi$Sym6sh0_rd!#BH=9is_nonneg!#;-59SatDivModCZ_div!sP&!sW'!#yN:>pow_po!t#'!#s$7!$1N$0!sj<:pow!sf&!#B~?2!#B`E8!sJF5!#@\H3!#AND!t`G3!sJF6!t9E!t\F7!#wF8or!$7X`3rdnC!{Yc2ed!#\zC1!$CL:?!s<26BvBase=bytes_le_to_Z!yu<7div_mo!$1#<6modulo!sF<=mod!{J$bound!sMAneg!sM25!wq$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#FA?!#Lp/2!{BD5Psatz!z18!sO8!sxL4!z`>3Pol!$=jA3!t6K5!sOK7!vVN!#LP6!#4$+!}zG7!#3\H!#N+E5!sIE4!~I85Fals!$H~s8apart_ij!~cZFillWinMem5!sp$!#L[j:zr_!#JT%!#Dtb=symex_read_le!#jl78eq_ind_r!~^<9mod_small!#Y$A9and_morph!sOB6eq_iff!t^9!#ZT$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[RDapp!#70<add_0_r!}NN3!#NyB1!#N1_9scs!#N2h=!t^%_of_rev!#]d73and!t~[!t7,7pins_okI!#E\h0!#=qdvv!uJc8vb_go!#P`e8f!soj7rg!so$I!#JPf!$:5hDGzA_8:sh_top_leS!{``7flat_ok!sk`6sok_ok!#JmBmod!#Jm1!#CoI>Riscv!sE+8store!u'\!xL,>!#8>$!su'!#<;2!#ip%e!#i-Ee!#5hA7!#k#%!#ES<to_na!#4,c8!zn&!{_W!$B$,6acc_in!ska<rng_acc_litZ!#8:M!#DoC2!sGC3!veY7!ve%F7accs!yu\!sl'8run_accs!#Vl_3cfg01!#4,_5aview!$CAd;entry!$g3$!v9a<!}-$F!#l#%!uR_9sym!$hm%!vCa6s!uT$00K!slg!tZa!uK-!#gp`3run!$T9=N00!#lW@5bv_eq!#9V`regs!#9Vd_reg!#=cdchanged!sndsr_pi!#K5Z!}L'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Gb^!v-+_log!#]7U7CatExec6wbytes!#\'RZ_to_le_!sc&!#H~56!#OY$!$$$9x01!$3NnDI_put!t\$D!$Yws!t$'!t#tset!$^ew:cset_adler!$<uf!t%&Lz:crc32_init!x'rs!t}&!x'g>!v%'etters@!$:Y&!w4n!t1;!y@+!v<nAF_!}Y%_ZD!~F^D!$h1$_!}o0K!#ii:2!s@<!#V0Z!$@%$:in_franges!vBoframe_keep3D!#\n;tra!#9sa6s!$Qq]!#;O+:!$`[$_sub".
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
(*                     the library path is written out: with CkZF6a required (crc32_z), a short `AsanCtrl` here no
   longer names Spec.AsanCtrl (the build of g8n: "cannot unify AgentSubmission.Spec.AsanCtrl.astate and
   AsanCtrl.astate" at gzr_stg's STMT) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock).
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
  | |- exists _ : list byte, _ => first [ solve [ spill_rd ] | side_fast ]
  | |- context [_ / 2 ^ 3] => first [ solve [ tail_shadow ] | side_fast ]
  | |- _ \/ _ => first [ solve [ apart_pick ] | side_fast ]
  | |- _ => side_fast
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
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

(* a store's range inside ZRF (the state, the pending buffer, the stream).                     the range is tried
   against the state's, the pending buffer's and the stream's entry first (one conjunction each); a bare lia over all
   eight ranges ran past the 900 s cap in gzb_blkR (      g8t: the third header byte's range) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx;
  (*           (proof only): each pick from Hx alone first, the old whole-context picks after it *)
  first [ (right; left; clear - Hx; lia) | ((do 5 right); left; clear - Hx; lia) | ((do 6 right); left; clear - Hx; lia)
        | (right; left; keep_arith; lia) | ((do 5 right); left; keep_arith; lia) | ((do 6 right); left; keep_arith; lia)
        | (right; left; lia) | ((do 5 right); left; lia) | ((do 6 right); left; lia) | lia ].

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
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; keep_arith; lia_nd0)
                  | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc
                  | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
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
(*                     gzb_blkR sits before the record's Context / Variables / hypotheses (as DGzA_1.gzb_blk does);
   placed after them its af_chain ran past the 900 s cap (       g8q / g8r: the first AF_wbytes_ZD step) *)
(** * DGzA_1.gzb_blk, its post with s1 = shadow of strm + 96 and s10 = strm + 96 (the hcrc call reads them) *)
Lemma gzb_blkR : forall regs m1 m X (regs0 : bvmap 5 word),
  DI m1 m X -> AF m -> FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 9 = zw strm ->
  getr regs 10 = zw 0 -> getr regs 19 = zw (S + 56) -> getr regs 25 = zw (S + 40) ->
  getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  0 <= ds_pending X -> ds_pending X + 3 <= ds_lit_bufsize ds * 4 -> 0 <= ds_gzhead X < 2 ^ 64 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x8c8)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x9b4)) : word) M s6a_rom)
    /\ DI m1 M (gzb_st X) /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ getr R 11 = zw (ds_gzhead X) /\ getr R 10 = zw (S + 16) /\ getr R 13 = zw strm
    /\ getr R 14 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 15 = zw ((S + 56) / 2 ^ 3 + 2147450880)
    /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (strm + 96)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13; 14; 15; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_8 ()) [] "#B,hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006_S1Df3f2f1O<g0086S1E!sY>Q1Df3O8g009JS1F!s>$f4f2O3g00:]S1G!sc,5flush!sI%5O5g00;oS1H!sG%2spf6!s\$=DS1I!ud%=^S1Jf9g00>_S1KQ!vn$?BS1L!v\/Mg00?`S1Ng00@<S1OQ15Q1MO2dO3O2g00@_S1Pg00AcS1Q!t9$Q!sh&!s%+1!s+$!wz$R!s|%S!s,%T!s,%UO2S1VO1S1WO3Q!tn$Q1Jf:Q!td$!su'1Q!x9%XO1S1YO1S1ZQ1NQ!t`&Z!t`&Q1P!tN4!s%D1!s%O!v7&[O1S1\O1S1]O1S1^O1!s$5S1_!s=7!sE,`!s,%aO1S1b!ur/;!ur-!tE%2!tK/cO1S1dO1S1eO1S1f!v#-f!v#,p,!w/$!s}-<!s}-!vf$g!s`-g!s`,g00B@S1hp,1p!t@%i!sm/=!sm-RO1S1j!sm-j!sm0CFS1k!tS1>!uR1!tV$lO1S1m!sl-m!sl1dS1np,1S!xJ1!wJ$oO1S1pO1S1qO1S1rO2S1sO1S1t!tC/?!tC12Q!vb%uO1S1vO1S1w!tK-w!yc/!tF3!{%&xO1S1yO2S1zO1S1{!t;/@!zx4!{c$|O1S1}O1S1~!t;-~!t;0g00DAS20Q1zg00D^S21Q1M!u,'!xm%22O2S23O2S24Q1aO2S25O1S2!~A%E;S27Q1kg00EWS28f>O1O2Q27Q1nQ28f?O1Q22!}r$G2S29g00GOS2:p,2dsO1!t9$7O1S2;O2S2<!sO$HnS2=Q!s}'IIS2>f@O1!sB$JcS2?Q!s7%Q!t|,;O1S2@O2S2AO!t<%K?!#6%B!#4s'ra!#5[-p,2HHO<Q2=!s%$7p,1K!sF$O2S2B!s7$2sp!tJ-^O1S2CO2S2DO!vJ$E!sb+Q1k!{}$2S2F!v2%!ym52!}#-!s+%|O1S2GO1S2H!}{42IO2S2JQ2DO2S2KO2S2L!t='?!vO%LZS2M!|Z&!wP+!s7&Q29Q1Mg00MbS2N!wK&O2S2OO2S2PQ!u9'Q!u9/g00O<S2R!sz3!s7&Q!sc%S!sc+T!sc2PBS2U!sc3U!t_2QHS2V!t_-WO2S2X!sz+Y!sz2ReS2Z!sz'S2[!s}'!s:&Q2<O2S2\!vF&]O2S2^!si/Q!#3u'2S2_!sd&!s:'!wg'qO1S2`O1S2!{]$b!st&cO2S2d!t_2T2S2e!yu$!u\/!s8'!|z%U8S2fg00UXS2gg00V8S2hg00VVg00X1S2i!uw'!te$jO1S2kg00YIQ!sA2lO2S2m!v<+n!tX/ZfS2o!tX-?!tX$!s8'g00[kS2pQ!tH$]=!t$3qO2S2r!t$+sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2!tM$EQ2zg00^VS2{Q1>Q1>Q2{Q1BQ1BQ2=g00_0S2|g00`8S2}p,3RNGg00aLS2~p,2fxfHQ1KQ1<!|--!#:+'!|-/1!s24Y!|+&30!|?3!s$,S31Q1NO3S32fFg00bMS33O5Q!tK'1!tK4!t<2!}h130O1S34!t<=5!t<&6f0Q33O5S37O4Q2=Q!#CKKQ1DfGf0g00c`S38fEO1!#4F$!#CNC0O8S39!z`&!#CR&0fDO3!s7$!#CP90O5Q!#CK-0O3O2S3:!xN%!#9f'1!#9f,|O!vs';O2S3<Q1PQ2>!tx$1!t;&!s]4j!sX&=!#;939O1S3>O2S3?O1S3@O3S3A!tJ<d!tJ+BO2Q1iO3S3C!sT<o!sT+D!tF'Q20Q3?Q2!u\$E!#:z$3FO1S3GO3S3H!sr<\!sr+I!sr/1s!sr&J!sr&KO1S3LO3S3M!sr9g!sm&N!sm0!#474!s%%uO1S3OO1S3PO1S3QO1S3RO2S3S!tF&T!tF&UO1S3VO3S3W!u:<2!v_$S3X!uB+Y!tS%3SO1S3ZO3S3[Q16Q15O1S3\Q1Ig00e2S3]g00eRS3^!zY$fYS3_Q3\Q3NQ!s/&=!s/';!s/&!tD,u!t<&!sH'B!s/'D!s/'I!s/'Yg00g9S3`Q3\O1O3!s$1S3aO2g00gYS3bO3S3c!u],3f1O2S3dQ1JfJf1O2O3!#Mi$i201rpB1120O2!s$7i211MpB0121O2i221R!s3$2O2f0!#57$!|b$LQ2yQ!#5;6Q2|Q!#51&!#3_'LQ32fJ!~b$Q!~bXKf0Q38fI!~]'!~86HO3Q!}_1!}B+I!}B,!|[%!|3%!{E%!zW%!y=%3[!w>$!vg'!v^%N!v^/!vY?!vT'!vO/!vF%=Q2QQ2x!vOMPQ32fN!vO^O!vO%M!vO>L!vO=M!vO`R!vO_!vF%=Q2TQ2w!vOMTQ32fR!vO^S!vO%Q!vO>P!vO=Q!vO`V!vO_!vF%=Q2YQ2v!vOMXQ32fV!vO^W!vO%U!vO>T!vO=U!vO`Z!vO_!vF%=Q2^Q2u!vOM\Q32fZ!vO^[!vO%Y!vO>X!vO=Y!vO`^!vO_!vF%=Q2dQ2t!vOM`Q32f^!vO^_!vO%]!vO>\!vO=]!vO`b!vO_!vF%=Q2nQ2s!vOMdQ32fb!vO^c!vO%a!vO>`!vO=a!vO`f!vO_nQ2sg00h9p!#WWd!#R9$D!#Q7%Dp,1KO!#X^$iM!t,^AO<Q2?!sw+g00jc!t|j!sO'O2S3eQ27!s6'Q1L!#]_$3fO2S3g!tD$l;!u;c=Q27g00mQQ!#gf%!uH%S3h!vR$!s9$!#Zz,1Q2GO1S3iO1S3jO2S3kO2S3lO2fd!z]Qhfgff!tP$g00ndS3mQ2}!#[P3!#[S4!#RH1v!#Ps0n!s,%o!s</!s9%p!t&:1Q!sT7q!tX=!#RL$n!sZ3!s^%rg00oe!uq>O6S3s!v?1Q2<fhfgO;!v&$116S3t!vgNifhg012GS3ufgO1g013aS3v!s2&59S3wfgO1Q2ifgO1O?!~K&2hQ2N!s?%!#^6'3!sB-V!sB%!#\q'3!s?':!s?%!#c8&O3!~$%!#50LmQ32fk!#50]l!#50$j!#50=i!#50<j!wr$!#50Zo!#50]!{I%3pQ3qQ3rQ!xv7jfi!xv$Q!xqPlfkQ3ufjO1Q3v!s,%w!s,$2i!ue$!xb1j!xb>j!xb;j!xb9!twRmflQ3ufk!tw%!s,$w!s,$2ifk!tw4k!tw>k!tw;k!tw5!zYMqQ32fo!zY^p!zY%n!zY>m!zY=n!zY`s!zY_!x4OofnQ3ufm!x4%!s,$w!s,$2ifm!x44n!x4>n!x4;n!x45f1!ttQqfpQ3ufo!tt%!s,$w!s,$2ifo!tt&g016QS3xQ2}fq!#m'+1LQ13O1g017TS3yg0183S3zO1Q2pQ2hQ3ufp!#q6$18RS3{!s:/O7!wg$!sy'!#m&&1MQ3y!s%$z!#8x$|!sr'v!s^%Q!sm&v!sm8U!sm-!s`+w!s`1w!s`-g019dS3}!se%!#^}&!vH&1SQ2i!sS$6!sQ%:oS3~!sQ$!sH$!sD'4!sD%<8S40!sA23!sA%=TS41!wZNrfq!sh'<g01>iS42!sL$!v]&!uu&!uB&!sQ'5!z{/!~'MvQ32ft!~'^u!~'%s!~'>r!~'=s!~'`x!~'_!yL$s!{64!z='!{+,r!yV/!s5&!z8/t!{#1!zr-s!zr1s!s`6!zr:!s`0w!s`0!zm$t!zm9s!zm&Q!zh%t!zM+s!zh&Q40!s<2!wB$!z^Puft!sc'<Q!zY-s!zY%!s,$!u%$!sL'!zY2!ut'u!vV<t!vV1t!vV3u!vV<!s`0w!s`0!vV$u!vV9t!vV1u!v@+t!vV-!s<1!vVUvfu!sc'!vV0t!vV%!s,$!u%$!sL'!vV-!~/MzQ32fx!~/^y!~/%w!~/>v!~/=w!~/`|!~/dw!yk<v!yk1v!yk3x!yk<w!yk1w!yk3x!yk9w!yk1x!yU+w!yk-!s<1!ykUyfx!sc'!yk0w!yk%!s,$!u%$!sL'!yk0!ur'y!ur<x!ur1x!ur3y!ur9x!ur1y!u\+x!ur-!s<1!urUzfy!sc'!ur0x!ur%!s,$!u%$!sL'!ur+!|]M~Q32f|!|]^}!|]%{!|]>z!|]={!|]_p+01A!|`d{!y2<z!y21z!y23|!y29{!y21|!xt+{!y2-!s<1!y2U}f|!sc'!y20{!y2%!s,$w!s,$!sL&5!{|0!u6$}!u69|!u61}!tx+|!u6-!s<1!u6U~f}!sc'!u60|!u6%!s,$w!s,$!sL&5!{@Rp+01CQ32!y;$!{F]p+01B!{I$p+01@!{L>~!{L<!s`'!{O`E!{O_}Q2}!tT$!x`9~!x`0!vP$!xM'!u2'!xf&!sB8!xlT!vs$!w_%!sl,!xu/!s:&Q3v!s0+w!s0'!sX,5!{7-!u/'B!tk/A!u/1!sB4!u/XC!sq$!sl-!u/3A!u/+A!u/+A!u/+A!u/'!{0PG!{0&E!{0aF!{0+D!{0=!u[$!{3@D!{3cI!{3_!xY'D!x=/C!xY1E!sB/D!xY[F!w9%!sl,!xY3D!xY+D!xY+D!xY+D!xY,!tf'F!tf/E!tf[G!sq$!sl-!tf3E!tf+E!tf+E!tf+E!tf%!z?PK!z?&I!z?aJ!z?+H!z?AG!z?@H!z?cM!z?^!x8%H!x8/G!x8[!{t%!sl&H!x86H!x8+H!x8+H!x8+H!x8'!tHUK!tM$!sn&I!tH6I!tH+I!tH+I!tH+IO1O5!yXPO!yX&M!yXaN!yX+L!yXAK!yX@L!yXcQ!yX_!wrRM!u$$!w@&K!um&g01@;S43!sG$O1Q2=!s{&!s6+g01ARS44g01BYS45!t7A!t,&LO1O!v}$N!so%3!so%CkS46!x,&hp,!v|$1=g01DoS47!v;$A!uE%f0O1g01EHS48Q1@O1S49O3O1S4:Q!sP++01Of1O1Q!sB%!vd%i231x!vi$!#mq&!zP1M!zP+M!zP+M!zP+M!zPTS!zP&Q!zPaR!zP+P!zPAO!zP@P!zPcU!zP[!sX%f0Q!yc%O!yc2P!s6$Q44Q!yYJO!yY'Q!se%!#5p$!yT$P!yT/Q!y$2R!y$4!x{0!tb/Q!tbSP!tb'R!se%!tb-Q!tb?S!tb>!z]2Q!z]+Q!z]+Q!z]+Q!z]TW!z]&U!z]aV!z]+T!z]AS!z]@T!z]cY!z]c!xl,S!xlSS!xl'U!uA%!xl-T!xl?V!xl?!tPPT!tP'V!tU$!tP/U!tP?W!tP<!z<2U!z<+U!z<+U!z<+U!z<T[!z<&Y!z<aZ!z<+X!z<AW!z<@X!z<c]!#5sd!xZLV!xZ'X!uO'!xZ+X!xZ?Z!xZ=!sg+Y!sg?[!sg:!yA2Y!yA+Y!yA+Y!yA+Y!yAT_!yA&]!yAa^!yA+\!yAA[!yA@\!yAca!yAe!wq$[!wq?^!wqI\!wq+\!wq+\!wq+\O1O5g01Ej!$2rB!tA$!wj$fb!#Dl&FoS4;!s_/!sK%!wn'+01]O8!sQ%H:S4<!#S}%!sH%!sD$4!sD%IDS4=!s8%!#EM%J[S4>!sV-p!sV,Q44!to,+01^!|,/!t&$g01KdS4?!s?0!$nC/!vo7`!#>{?!s$'!sx$!uk4_!uk/^!uk$Q!uf+_!uf'^!u6&!ua$^!#9y%>!sL-p!sL/!u\1_!uC/!sx$Q!uW1_!uWDa!uWF!}mPd!}m&b!}mac!}m+a!}mA`!}m@a!}mc!$JM^!y%5a!y%/`!y%2b!y%'a!y%/a!y%2b!se'a!y%8b!xm/b!y%6b!y%Dd!y%H!u/-c!u/'b!u//b!u/2c!u/'b!u/8c!ts/c!u/6c!u/De!u/D!{0Ph!{0&f!{0ag!{0+e!{0Ad!{0@e!{0cj!{0_!xY'e!xY'd!xY/e!xY2f!xY'e!xY8f!xE/f!xY6f!xYDh!xYF!tl'f!tl2g!tl'f!tl8g!tX/g!tl6g!tlDi!tlB!zEPl!zE&j!zEak!zE+i!zEAh!zE@i!zEcn!zE_!x>$h!x>2j!x>'i!x>8j!x&/j!x>6j!x>Dl!x>D!t]-k!t]'j!t]8k!tI/k!t]6k!t]Dm!#WxA!ysM20!ys&n!ysao!ys+m!ysAl!ys@m!ysb22!ys_!x/'m!x/'l!x/8n!ws/n!x/6n!x/C20!#]%B!tB3o!t-/o!tB6o!tBD1!#Vs?!yIN4!yI%22!yI`23!yI'21!yI@20!yI?!sc$!yI`6!yI_!wl021!wX-22!wl522!wlD4!#[aB!sn$3!t&63!t&D5!#U_=!xnN8!xn&6!xna7!xn+5!xnA4!xn@5!xnc:!xn_!w@$5!wT66!wTD8!#Z5D27!slD9!#UG:!x@O<!x@&:!x@a;!x@+9!x@A8!x@@9!x@c>!x@d9!w>D<!w>:g01Ll!v'$!vN+!yz$IO5g01NBS4@!#9\$2;Q1z!$Yn&!s%/|O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FQ2!w$$:!#ZB%O!w@$<!t;/;fJO5Q!t6+<Q3?Q4F!uH+!s]$P^p+02=!s]/<fK!s]/=Q1s!s]$!wZ$<O1O5!x%$!%?8:!w?$O5!zz$!sj'?Q1n!$qr&Q1DO2S4GQ3RO2S4HQ4F!%;J98O1S4IO2S4JQ!{u$1aO2S4K!t'74G!$os+3XO1O1S4LO1S4MO2S4NQ4FQ4J!s_:2!s}$O!tW/!~#$!$pl+lO1S4PO1S4QO1O2!t\/R!t\C12Q1\O1S4SO1S4!#oM$2S4UQ4Fp,1S!seDx!sX$!sZ$V!sZ$!$vy%!s^=T!sT%W!vx<3O!u<3X!u<G}!tX&!t+$Y!vM4!wq%Z!s}/[!s}C!%RK'2S4\!wk$Z!sY@3Q!sT']!zR$5!u-Gv!u-/^!u-$z!s^@4L!sT'_!u\&!zV0:!sB%`!tJGe!tJ/a!vR,4`!vF/b!}#/!sn12!%`O$4cO2S4d!sg$!tZ&!$Zv0!s$,!#8@OD!#8@%B!#8@`C!#8@'A!#8@@@!#8@?A!vH$!#8@]F!#8@^!wG'AQ!#4D$!#3p3BQ!#3P9BQ!#3E$!~l4BQ!~G;BQ!~,?BQ!}u%!}O4BQ!}0%!|i4BQ!|O:BQ!|::BQ!{s:BQ!{^%!{H4BQ!{%%!zn1BQ!zVK!sq-C!vi;C!vi;C!vi<C!vi@C!vi;C!vi;C!vi;C!vi;C!vi;C!vi;C!vi8C!viH!~?PH!~?&F!~?aG!~?+E!~?AD!~?@E!~?cJ!~?gE!z;;F!z;;F!z;<F!z;@F!z;;F!z;;F!z;;F!z;;F!z;;F!z;;F!z;8F!z;J!so-G!vN;G!vN<G!vN@G!vN;G!vN;G!vN;G!vN;G!vN;G!vN;G!vN8G!vNF!}aPL!}a&J!}aaK!}a+I!}aAH!}a@I!}acN!}agI!yx;J!yx<J!yx@J!yx;J!yx;J!yx;J!yx;J!yx;J!yx;J!yx8J!yxH!sm-K!v3<K!v3@K!v3;K!v3;K!v3;K!v3;K!v3;K!v3;K!v38K!v3D!}'PP!}'&N!}'aO!}'+M!}'AL!}'@M!}'cR!}'gM!y]<N!y]@N!y];N!y];N!y];N!y];N!y];N!y];N!y]8N!y]F!sk-O!uo@O!uo;O!uo;O!uo;O!uo;O!uo;O!uo;O!uo8O!uoB!|LPT!|L&R!|LaS!|L+Q!|LAP!|L@Q!|LcV!|LgQ!yA@R!yA;R!yA;R!yA;R!yA;R!yA;R!yA;R!yA8R!yAD!si-S!uO;S!uO;S!uO;S!uO;S!uO;S!uO;S!uO8S!uO@!{hPX!{h&V!{haW!{h+U!{hAT!{h@U!{hcZ!{hgU!xy;V!xy;V!xy;V!xy;V!xy;V!xy;V!xy8V!xyB!sg-W!u4;W!u4;W!u4;W!u4;W!u4;W!u48W!u4>!{,P\!{,&Z!{,a[!{,+Y!{,AX!{,@Y!{,c^!{,gY!x^;Z!x^;Z!x^;Z!x^;Z!x^;Z!x^8Z!x^@!se-[!tq;[!tq;[!tq;[!tq;[!tq8[!tq<!zOP`!zO&^!zOa_!zO+]!zOA\!zO@]!zOcb!zOg]!xC;^!xC;^!xC;^!xC;^!xC8^!xC>!sc-_!tV;_!tV;_!tV;_!tV8_!tV:!yqP!$Pg%2!$Pg`2!$Pg'2!$Pg@2!$Pg?2!$Pgb2f!yqga!x$;b!x$;b!x$;b!x$8b!x$<!sa-c!t;;c!t;;c!t;8c!t;8!y;P!$Nr%2!$Nr`2!$Nr'2!$Nr@2!$Nr?2!$Nrb2j!y;ge!we;f!we;f!we8f!we:!s_-g!sx;g!sx8g!sx6!x]P!$M2%2!$M2`2!$M2'2!$M2@2!$M2?2!$M2b2n!x]gi!wJ;j!wJ8j!wJ8!s]-k!s]8k!s]4!x#O3!$K>%2!$K>`2!$K>'2!$K>@2!$K>?2!$K>b32!x#gm!w/8n!w/4!wE%!&P#B!v=$!$k0&R6S4e!w>$O!$jj%SMS4f!t1%30p!$j>$TZS4g!$Lb%!sB+!&\>,O!sB5R!sB>!&[='W!sB5!$<M,!sB3!u_'g01U^S4h!sG%2h!s%$7!&Y^+f1O2S4i!&Yu$f!wH$S4jQ2mO2S4k!&^a$f2O2S4lg01VfS4m!t2&5f4f3O4!wt%S4n!w}+000i244len'!x3$4i252P!s2%5!vV%X2S4o!tz+4GQ1Q!w7&O2S4p!t{$g01YBS4q!w7,!u5-o!u50rQ27Q4jQ2rO2S4sQ!t[1!tS%!tM/Z^S4t!w^5!$EP$t!v{5!s?1!&]9'!{v$!v@$Q2qO2S4u!sK&1!to,Q2q!{8'!{29O!#=3Q35!~S%33!~S`34!~S'32!~S@31!~S?!sc$!~S`7!~S_e!tQ&Q!{c/!$O>%!}:33!}:>3!}:>3!}:>3!}:>3!}:+Q!}514iQ4kQ4lQ!|Y+8!|Y1v!z|>Q!|F+3Q4GQ!|:&Q!|5%3!|5/4rQ4sQ!ssBt!v853!s?0!{l93!{l3!{a+4!{aT!vQ-4!x$94!x$>4!x$>4!x$>4!x$>4!x$M9!x$1w!x$H4!x$54!x$6w!x$E4!x$;4!x$;4!x$<5!x$P!#4aO9!#4a%7!#4a`8!#4a'6!#4a@5!#4a?6!#4ab;!#4a^!y{'6!{R97!{R>7!{R>7!{R>7!{R>7!{RM<!{R1x!{RH7!{R57!{R6x!{RE7!{R;7!{R;7!{R<8!{RR!vO-8!wg>8!wg>8!wg>8!wg>8!wgM=!wg1y!wgH8!wg58!wg6y!wgE8!wg;8!wg;8!wg<9!wgN!#49O=!#49%;!#49`<!#49':!#49@9!#49?:!#49b?!#49f:!{9>;!{9>;!{9>;!{9>;!{9M@!{91z!{9H;!{95;!{96z!{9E;!{9;;!{9;;!{9<<!{9P!vM-<!wI><!wI><!wI><!wIMA!wI1{!wIH<!wI5<!wI6{!wIE<!wI;<!wI;<!wI<=!wIL!#3ZOA!#3Z%?!#3Z`@!#3Z'>!#3Z@=!#3Z?>!#3ZbC!#3Zf>!zs>?!zs>?!zs>?!zsMD!zs1|!zsH?!zs5?!zs6|!zsE?!zs;?!zs;?!zs<@!zsN!vK-@!w'>@!w'>@!w'ME!w'1}!w'H@!w'5@!w'6}!w'E@!w';@!w';@!w'<A!w'J!~vPE!~v&C!~vaD!~v+B!~vAA!~v@B!~vcG!~vgB!zU>C!zU>C!zUMH!zU1~!zUHC!zU5C!zU6~!zUEC!zU;C!zU;C!zU<D!zUL!vI-D!ve>D!veMI!ve050!veHD!ve5D!ve5!ssB!uq'!ve9D!ve;D!ve<E!veH!~:PI!~:&G!~:aH!~:+F!~:AE!~:@F!~:cK!~:gF!z7>G!z7ML!z711!z7HG!z75G!z761!z7EG!z7;G!z7;G!z7<H!z7J!vG-H!vGMM!vG12!vGHH!vG5H!vG62!vGEH!vG;H!vG;H!vG<I!vGF!}VPM!}V&K!}VaL!}V+J!}VAI!}V@J!}VcO!}VgJ!yqMP!yq13!yqHK!yq5K!yq63!yqEK!yq;K!yq;K!yq<L!yqFg01\2!y0C!'&~>Q4Dg01]IS54g01^4S55Q4DQ4FO!'Uf$L!'bo$56!%1`$57g01^LS58g01_1S59Q2hQ55Q2fQ2?g01_PS5:Q4DQ56g01`2S5;!sH$6O2S5<Q4FQ4IQ!s:%!sw%=O<Q3`g01`LS5>O1g01a8S5?Q!s3'XS5@Q2h!s3$b6S5A!s3+TS5Bg01c8S5C!s;'ccS5Dg01dBS5EQ5Eg01dbS5Fg01eBS5GQ2hg01emS5H!tf,Ig01fPS5JQ!s<%!th%KO4g01g7S5LO7g01gWQ!t6&Q5FO2S5Mg01h9f0f2Q5;Q3]g01hkS5NO2S5OQ1I!s9%iKf0f2O2Q5NO3dg01j7Q2hQ1kf1O3O4S5Pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q57f0i297__arith!s<$9O4O>Q46!xt%g01jVS5Q!z~%g01k3S5Rg01kOS5S!s<%O2S5T!xm%kop,1K!yQ%!y6%!yV-O6S5Ug01m;S5V!{w&1kQ1kO4S5WO4S5XO3g01m[S5Y!sF&5XO3!%A/$2!'1s$!$'[+n8S5ZQ1<f0O2S5[!y}%5[Q2bO2O2S5\p+01cf1f2f1f!{T$i2:2Hx!~v$:!s+$!t#$5\!%B0-3!&6w1!sQ$!%B0%nb!|/^!'2i$g020>S5]!%v;&2S5^Q2=Q5]!#os&2S5_!s8%!~`02S5`!s='!'d3/5a!s='!#Jt,2S5b!s='!#34,2S5c!s=&!#5^-2S5d!sQ$!#3F-2S5eO2S5fO2S5!te$!sO$iO2S5jO2S5k!#89$5^Q5k!#:7O!$ft%3!$ft`3!$ft'3!$ft@3!$ft?3!$ftb3!$ft^!v[&=Q5_Q5j!vdP!$ap%3!$ap`3!$ap'3!$ap@3!$ap?3!$apb3!$ap^!v[&=Q5`Q5i!vdP!$]O%3!$]O`3!$]O'3!$]O@3!$]O?3!$]Ob3!$]O^!v[&=Q5aQ5h!vdP!$Yd%3!$Yd`3!$Yd'3!$Yd@3!$Yd?3!$Ydb3!$Yd^!v[&=Q5bQ5g!vdP!$VW%3!$VW`3!$VW'3!$VW@3!$VW?3!$VWb3!$VW^!v[&=Q5cQ5f!vdP!$T$%3!$T$`3!$T$'3!$T$@3!$T$?3!$T$b3!$T$^!v[&=Q5dQ5e!vdP!$R/%3!$R/`3!$R/'3!$R/@3!$R/?3!$R/b3!$R/^!v[$g021OS5lg0220S5mg0238S5n!#O^%kg024>S5op+03mg025BS5!&v#$_Q2hp,1S!s0%Q1V!s9'!'Q&%!s=&!#Bm&!s5%2!vR$j!s6,Z!sE1>!sE+`Q2hO!'ni1g025_S5q!s0$6fS5rg027iS5sO4S5tO3S5ug028mS5vg02:5S5wg02;=S5xg02<ES5y!%aI6!s%a4FO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6Fg02=MS6GQ3RO1O2S6HQ22O2S6IQ1a!u$$zO1Q6GQ1kO1O4S6JQ3_Q!xg$>UQ5Ng02?]!sF'!sN/K!sN+@OS6Lg02AWS6MQ5wQ5xQ5yQ!t^%NQ6GQ3>!tJ%O!tJ&PQ1aQ1!+4x$!%Yo$6QO3S6RQ6MQ6FQ3RQ4MO3S6SO2S6T!t8%Q5vQ!s`%!u+6U!sJ&!te'Q6LQ!t[+!tS%1y!tS%V!tS&WQ1aQ!tF%XQ!t8%Y!t8-W!t8:Z!t/1yQ!w9%[Q4c!%]&01Q1oO1S6!&E`$!u[$]O3S6^!t;&_!t;-!sd$4FQ6FO4S6`!uC96NQ3>Q2@O3S6a!sk&b!sk-NQ1yQ4FQ!{;%!xn%cO1S6dO4S6e!sP03>!sP-!sK$fO1S6gO4S6h!va7gQ6dO2S6i!v\&j!v\,kQ6aO2S6l!s^-k!tn&m!tD-j!vp:n!ue7a!uh$iQ1kQ22O3S6oO2S6p!ti7i!ss$L!+;[&6qO2!ts&r!ts,s!ts&t!sh-sQ!s|%u!s:1!u/$v!u/-r!u/:w!wn95wg02B]Q2@!tm-MO1S6xO2!tj+y!tj,z!tj&{!sm-z!tj&|!s:1!tj$}!tj-y!tj:~!tj;!{w-r!{w$70!t`%71!t`+72!tL%73!sc,72!tt%74!s:1SO2S75!t`,!sm%!t`576!t`3!zr&r!zH-fO1S77O1S78O4S79Q3`Q5mO1O3S7:O3S7;O3S7<O3S7=O3S7>O3S7?O3S7@O3S7AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7!v&$RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7Zg02CeS7[!#;r&!#;3+2aQ3SfPg02E:Q2jO1S7\!'gw%2kO2S7]g02E_S7^Q1z!+,G$7_!'h@&zO2S7`!sU'!sB$a!s4'4O!#l+/S7bQ7^!tF-!sT$cQ2_Q!sZ,0!sF3d!sk3eQ7!&N$-!sK$fQ2[!sk0!sF2g!sk3hg02FPS7iQ1MQ2CO2S7j!$^A%1MO2S7k!sr'C!#dh%kQ2D!sl3l!u|'!sY$mg02G8S7ng02GTS7o!t&%f1O3pB0000i2;2HapB012;S7pQ7mQ7n!t6'!t'/!sF$qQ!tl&!{e$rQ!ta,2!ta,!uT$s!td1t!t#&!tO&2!tO,!tI'u!sH'a!tA1v!tA&3jO2S7w!tA,3j!tA+3k!u|3x!t>03j!t>5y!ua0!sh0!sF$z!y-$QQ2b!#6$'2S7{!uU&|!s^&7{O2!xS0!sH+}!ta3~Q7^p,1!+55%80Q2F!s`/!sA-1!sa282!tZ'\!tZ-83!sU&4!sj&83!tZ2!sH+5!sw36!sw'J!sw/7!sU&8!sw'7!sw3!sH'9!sw3:!y/'@O2S8;!y/-@!y/,AO2S8<!s_1=!y/1@!wo48>!zR1!sk$?!wr08@p-0Q2hQ3`Q5>O1Q!#lI'2H8S8AQ2hf!uW$BQ!#lI'2HVS8C!#k4+DQ5E!s%$Fg02I:S8D!sB7Q5B!s=9GQ2h!#lH%1kO2S8Eg02I^S8Fg02JES8!sG$1!v[$HO4Q5LO7S8Ig02JhS8J!s{7f3O6S8KO7S8LQ48Q5EO1Q8IO8Q5MQ5P!#l8$!#l+$!#k{$i2<4__x1!vW$<i2=4__p!s4%=S8M!vB&!#jL%kf0O2S8N!v7%O!s:&!s3$P!v{-<!s+$=S8Qf0Q2c!#5_'p+03NO3!#m-$i2>8__sat241!s8$>i2?!s8'2!s8$?i2@!s8'!s\%@i2A!s8'4!s8$Ai2B!s8'5!s8$Bi2C!s8'!ua%Ci2D!s8'!um%Di2E!s8'8!s8$Ei2F!s8'9!s8$Fi2G!s8&50!s8$Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M4cstr!s4$M!zR3Q!#sp%!zH'!yhA8EQ!#s8'2aO2S8R!yS&!xs;!|z'aO2f!ua%9Q7\Q7]Q7_Q7bQ7cQ7eQ7fQ7h!}i&1LQ4TO1S8SO2S8T!}q,8S!}q,1Q1M!s7$S8U!~Z3V!}y08S!}y5W!}y0!sh0!sF$XQ7jQ7lQ7pQ7qQ7rQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ7|Q7~Q80Q82Q84Q86Q88Q8:Q8;Q8=Q8>Q!~f$!~i9Q!~Z,Q!~U<KLS8Y!wT8!~l:8K!x,@g02L0S8Z!x8$HQ8RO3S8[Q8F!#30&!x@$\!x@&O7!t5<!~~94O6S8]!yWB[Q8Fg02LSS8^!#4R,MO2S8_Q10Q3iO1O3S8`!tU+O7!#3u'!t&EQ!s}%!sr%4T!sr%a!sr'!#4Z;!#4R$!#4J$i2N4__p!#YP$N!x1+g02M6S8bQ2=f1!yQ$nf0!{l&c!vZ$O2Q2=f2Q27Q8cQ3k!#ZG$!sQ&1!sQ&d!z-3!#5%%!s+$Nf0!sU$!+#U4!s%A1!s%R!sk8;!#RE&O1O1S8eO1S8f!s:/!s$WS8g!#7K'O2Q2_!s4+fDO!#4b$!#5j$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Li2O!#5d&!x]%Oi2P!s8'!xi%!x{%M!#4C<!~hi!~bC!#=uU8H!{V$!~,'!|X%3RO2S8hO3S8i!#=n'j!soBiQ5JQ8[!~W,!|4@!#=L'f0!{j%!tB%kO2S8lQ2?Q8kQ8c!#c&$112<f!#Kv+O1S8m!sr$!xc~!s+$MO:Q2{Q5?!'9q$8nQ8n!#f1&?Q8nO1S8og02MPS8p!#OV%lQ!+k~%2NPS8qQ!#dS$nQ!#dNdk!#dN@k!#dN:Q5qO3Q5rQ5sO4S8rQ6I!&:j%O!'qw'O4g02OTS8sQ8n!#A|$!+p=%2hg02P6S8uf0O1Q8qQ8r!#T~'2O3S8vO2i2Q2bs!xH$QO2eQ!#gP+Q5tQ6JO4eQ5lQ5mQ5uQ6KQ7Y!$4:%!#E-$w!t7%Q8q!sU$!t''S8xQ8xO3!sv4KO4eS8y!sy-TQ7Xg02Q3S8zQ3?Q4IO2!$-f%2hQ4IQ1kO3S8{O1S8|!s<&3!+eM$9Q4I!+\V%4IO2S8}O2g02QTS8~!s;+90!#jo+g02R4S91!t6+!#?5$!sN%2!#Eb'Q90!sB%90!sB$!#7V&g02R[S93!se/!to%2S9!$<R$!s7$!se%7Q90!sB$!se-SBS95!se+8{!v\'}!u\$!sM,hS96!sM590Q3?!sM'Q8}!s:&2h!#4l&!#4Z-!#4N,!#?x3!#HJ&!s%13_Q5>g02TNS97g02U:S98!y\%UcS9!$:V$zO2S9:Q!s?'VLS9;!s1%W5S9<!s1&VS9=!#O-&9>Q!sb%4EO2S9?O3S9@!sg+X4S9A!s1&]S9BQ!$9C&9C!s]'DO2S9DO3S9E!s]%!s?'BO2S9FQ!sf$Q!sV+!{~'2S9GO3S9HO3S9IO3S9J!#n2%YFS9KO2S9L!uj%Q!s/,7!t01FO2S9M!s:'?!s/'!tV2CO2S9N!tV4!vI$OO3S9P!~/+!tF%Q!t='Q!#8c&!sG'S9R!#P=,Z2S9S!s{$!s+4!#I-%f5Q!#P_$6O2S9TO4f6!sA'O4f2!s2-1!s_23!s_&4O2S9UO4S9VO4S9W!#EnA!s=;!#JVFK!#:0&9X!#PP+!#;@VEQ8FQ!#Qz$3OO2S9Y!t$+Z!saA9Y!tX0O7O8S9[!t\,!ujOg02ZPS9\!u7U5Kg02[4S9]Q8E!tY'6S9^!#FhI!#>2$!#Tr$8O2S9_!#>=&>O2S9`O3Q9]!sM%g02[[S9a!tE%Q8!{t$bQ9YO3S9c!#G?+!uxC!#KOP!#J@88O6S9d!uRN2!#3J'e!#Ku$9f!xh$!#Kj&S9g!#Km<!#XjE8gO2S9hQ8FQ9e!sz+i!u6;9O6S9j!#KX/!vMh!{SF9_!tm+k!v_G!y$+2IO2S9lO3S9m!vZ0!vWZ!vL&!t]'!sSB!tA%!#O2-S9n!v[D!te[g02\>S9o!yX-[O2S9p!s4'1!yf+qO3!vo+r!x^;:O6S9s!x\E!{7GZ!z4,1UO2S9tQ8hO3!s9'LQ8eO1S9uO2O3S9v!w'$q!tq+w!tQ,Y!tQ\!#JB&6Q!t3%x!#J^+9e!t\$S9y!xFH!s[+!$Oc%MO2S9zO3S9{!#KZ/8\O3S9|!#6k/}O8O8O8S9~O8!#T?Bi2R4__x!#T9$Ri2S4__x3!s4$Si2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x6!s4$V!#U,$!#T}$i2W4__p!sj%W!#AD>!#D>,f6O2S:0Q2?f6!#D?/S:1Q8{g02\aS:!s:+!+EQ&1nf6!#78$:4!#F-'f2O2S:5f7O2S:6!#CS+bQ2=f!#i`$nf3Q2a!&]K&:7O!tX'8gf3O2S:8f9O2O2!s[%!tq&!sv$9!sf&7!~U%::!#W>+!sf&!sM$;Q27Q::!#WI,!sE&Q1Qf7f6O2O2f<!#Wa&!s%$UQ3RO2Q9uO2S:<!sm%=!tO$!t?$6!yk$!tI%3RO2S:>!#XH'7!y6$!sL%!uH%?!v`,!s+5S:@!s;2!#Xr&R!s+$S!s+$T!s+$U!s+$V!#Y8-!s+$Wf0Q3lQ27Q2b!u\$S:AQ2_f8!$T_-K!#W1+9f=f>f@fTp+03Cp,3HKWO?S:!#Q>$9i2X6__sat!z[%Xi2Y!s6%!#f_$Yi2Z!s6%!#R4$Zi2[7!s6$1!#cy$[i2\!s7&!#f[$\i2]!s7&!#fZ$]!#Qk$!s+$0i2^1q!s1$^i2_2H!#fk$_i2`2H!sU%`i2a2H!sr%ai2b2H!t7%bi2c1!#Rw$c!wc+!#NZ&PO2S:C!wo'!s<'FO2S:D!w{&E!xb+:D!~4%:F!s4$C!y_&!#P05T!#P00UQ7WQ!#|1+!#sM$IQ3?fd!#YZ~>Q8@Q8MQ!#m/$!$Z7$+03b!#m&&!s+$!#Vm}S:G!#jyf9l!#6~'!#jn@I!#jn+S:H!vx<8TQ8VQ8WQ!#iJ~!#iJKQ!#iEo!#9]+9lO3S:I!#DI0:J!#i8=!#huA!sr&!#hRT!s_&!#h?P!#h71Q!#h23IO2S:K!#h22:K!#h25!sQ$L!#h2E8gp,1SO2Q2Fp,1SfX!#ed~!#ed$!s+$O!s+$!#eL%S:!#eO~!#eO~!#eO,9`O3S:N!z6+O!y9BNQ5JQ:I!#HU+!#eDQ>O2S:PO2S:QQ2?Q:PQ:K!#eD-!xF$!#8j$!#e<~!#e<,!#e4-8oQ!#e#2!#bX&P!#cB5Q8tO3Q8vO2!#ba;U!#ba3VQ!#ax/YQ7UQ8zQ1z!#^n%!#a]&1z!#a]/!sF&S:RO2Q8~!s6,S!#aX+Q91!sn+!#aH-:!#ys%:S!#D//Q93!sU,!#a8,!sU%7Q:S!#a8/Q95!tt,!#`d&:R!#a3,Q96!sH6SQ1z!sH+:R!s:&!#a-j!#\a+Q!#[ED!#X{ZQ!#X'P!#Qv'1yO2S:T!#Wx$!#WW6!#JfF!#J^$!#JV$!#JN$!#JF$!#J>4!#J6D:1Q!#IX01yO2Q!#IA,!#F>fQ!#EQ&!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#Dj/!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#DH4WO2S:U!#DH$!#D2&!#D#%U!#D#<Y!}N1ZQ7T!#D#51zfdQ:GQ:HQ!#8;~!#8;~!#8;-:TO3S:V!#8;'W!#8;AV!#8;`!{d%XO2S:YQ2?Q:X!#8;~!#8;nW!#8;XZ!yk1_Q7Sg02]>S:Z!$z1XU!%':$3zQ4DQ54Q55!s2%!#r['56O2S:[Q58Q!%&y0Q5:Q3zQ1kQ8w!%&}$Q5<O<!$5XgI!#I]B:[!#IU&O4!u,&4DQ5z!u,%56Q1gO2S:\!u,9!t|'Q5zQ1g!#wW&!sX$]!u8c5I!$7j+!sy%^!uCD\!uC,S:_O@S:`g02^US:aQ5RQ5TQ3zg02_\!%&3@:bQ5WO4S:c!s\&4DQ!s:+dO2S:e!#3h~!#<6/!s%2Q!#8w4!#vP&!#s[25|O2S:f!s:03!s:$gQ9OO3S:h!#s/%!sf4!#vv%Q9MQ:g!#sV+:i!sP&!s/+!tA3{O2S:j!sd-hO3S:k!t6+!#t30!#>M+!#s}-U!#sU7!#t<87O2S:lO4f3Q9TO4S:mO4S:n!#P-Y!#>nF!#fs$HQ9qO3S:o!s-&p!#lI/!#giAfQ8FQ:o!#7R+!#lSo9jQ!#nl>9iQ9sO7S:q!tGs!#iS9;O6S:r!#:]Ap!#mIl!vw+S:s!tb;<O6S:t!wBH!tV9!t%==O6S:u!t#\!#7{B!#sH/:v!tT;>O6S:wO7S:x!tW}!#oS%dO2S:!#l>&S:z!tb;?O6S:{O7S:|!v;~p!tW+}!tW;@O6S:~O7S;0!#q$f!u|%7O2S;1!#uc&2O2S;2O3!ta$a!sM-4O2S;!#qD&2;O2S;4O3S;5!u,';6!tba!u|$;1!su+!zGD!#rRg!#5m+tO3S;8!#r`&]O2O3S;9!u~$!#rRH!#r9-!so+4c!so%:!#3$'!#r<$!s$1!#N[^i2d4__x7!s4$d!#Ni4i2e4__p!#re$ei2f4__p!#re$fi2g4__p!#re$gi2h4__p!sp%hi2i4__p!tR%i!#=mP!#MV'1Q!%E?$S;;f2O2f!,yS%8dQ;;O!#qX'!#r5'2!#r5+!#qJ-!sg$<f9O2S;=!s[+;!t2,2f!z]$>f4!sd5Q;>!#qc$!#q}13f5O2O2f>O!#tv,5O2S;?f@!s:/!{R$@fBO2S;AQ2=Q;@fDO2S;B!u+&:!|E&CQ29f;!|'&DO2Q;@Q27Q:<!si%E!v50:!#{+$;F!z&$Q1nf;Q3R!#c2,;!#rt&Q;F!y]%!#rr=!s+J!#SoHd!#Su4!s+$e!s+$f!s+$g!s+$h!s+$if0Q2KQ2]Q2c!#s\%1n!%Em+;GQ3k!uM&kQ3hO2Q:AQ2!+7/+!#Rh$!-/{'28p+04<!s>$!#t1+!%+P$AfCf[p+03Fp+03Op+03Sp+03cp+03lp+03m!#tK%!#Nc$!#OY~B212Mi2j1!ss%j!#V43[O2S;H!xN%!#V40;H!x@+!#OG3_!#OG0`Q7Rg02`oS;I!$pE+nQ1V!si$S;J!&SQ-!#wX+lg02b=S;KQ2!$GZ,2h!#Z7&!sN'0O3i2k1z!~E$k!#V~~!#V~E!#VgB9]Q!$d|'!#62@S;L!uc+f0f0O3!{e%S;MQ!$M8~!$M8-Q8~!w@-1Q1M!#eA&f!%/%$;NO2S;OO2S;PO2g02b[S;Q!sZ,;PQ5!#db$_Q2!%}G,;PO2S;R!#4S%!sB1!t6/4IO2S;SO2S;TO2S;U!t3$c>S;VQ2_Q;R!s+$Ug02cgS;W!sq$_Q5;p-0Q2_O2O3Q58!#7|&?!vh$!v|$3!s4%!$;C$dMS;XQ2?!%Ry%1i2l1y!sM$l!sS%S;Y!z^5!#Sy&!$Qn&2Q;PQ;Tg02dkS;Z!#9J521!tO0!s191!sS&5!$GY%eQS;[!ty+f4S;\Q21!ty&4O2i2m1m!sc$mi2n1n!s1$nQ1MQ1M!tq'MO2Q;OQ;SQ!tf99!tfF9!tf/Q!ta'Q;\Q29!t\,!tW%!tR&!x-$Q5=Q;NQ4Ig02fXS;]!#Wr%!s%&f!s%$!tA859!t;&2ff0O!%9~&3S;^!%^/&=O<S;_OBOBS;`O<O6!~[~!~[%!$hN$!zO%a!$hF+;!$hF+;T!#;&0S;b!$h;/;!$h;4;c!$h;/!sh0!sF$dQ!#|yX!#P;9I!#4TA!$dS31^O1O3S;!#Ll';fO7S;g!#F<+!t8ZHQ5J!t8-<O3S;h!t3+iO7S;j!#E2B!y8$=Q8NQ!$e'$2DO2S;kO2S;l!s?$P!~9$Q!-E0$S;m!#?2-!$\g,p+03PO!$0K$!#{h~!#{h3O4O3O6O8!#ePM[O2!#<m$1Q4F!#eK&!$U~%!$Zh/FO2O3!#eb=`!#vw3Q!#vw0bQ7PQ!#eob!%2F%!#et+!s7+O!%j-'3O1!#e~$;n!#e~9!s[&!sS+!#52$!$~J';o!#f@k!$BO'!t%'p!#fPH;n!#fP,:_O@S;qQ!#d-+!u7&!#cU&;rQ:dO2S;s!#@B~!#@B&!#3H5!#`f$!#`\$!|%$tf!vG+O4S;u!#`Zv!$/e$!#Y?+;v!#`AF!#Aj'!#Z|-!$Fed2@O2S;wO3S;x!#S-S!$+>'!$1{IR!wM&!#H3$:Kf!yq$yQ27Q8d!%k[$!$Ad+1!tj&z!#Pc$3RO2S;{!#Mq'2!$Ag'1!$+\$;|!#Ms/!#M='!#57-,1SfA!$;4~!$;4-!s+$!#Jp4NO2S;}!uS&~!#Js2}!uC%<0!#Jv7b!#4[0eQ7OQ!#Jq-zQ4F!%P<,!s0+p+01`Q!#Jf$!sE-!#Jg&!$kF'!#H2$!#Jc~!#Jc';LQ;Mf0!#P8%;O1!#x/~!#x/-Q8~!uz-;PO2Q;Q!s80!#I#&!%4&$!s?'O2S<1Q2?!sc2S<!#W;%!sC4TO2S<3O2Q;VQ<1Q<2!s+$3Q;W!s/$1!#Hs%<1!#HsA;Y!xA7!#DH&!tm,!#HL$Q!#D6~!#D6,;aQ;bQ;cQ;d!#\7;!#q]2!$gA'D!#qR$<4!#rb:FQ!sB-!#qn+!#qj8!#qS19UO4!#qZ'3O2S<5!#r%C5O2S<6O4S<7!#r_-O4S<8!$C6p!#iQLuO2S<9!#8t&<:!#7~F<9!#fp%9qQ;4O3S<;O3S<<!#oHl!t`-=!sVA!tD&!$]n/<>!#oZZ!#lH;7O6S<?O7S<@!t&Z<:Q9dO7S<A!#nm~!xB$cO2S<B!v`+CQ9jO7S<D!#lyfHQ;2O3S<!t>$<;!t3+F!uLDI!sH+;j!#iIi!$8xH!$Z:-!}`$G!#=t%3Q29f1!#e]$<HO2S<I!#g:,:8Q27Q<I!$IQ'S<JQ2=Q;?f6O2S<K!s3&8O2S<L!s3&:O2S<M!t-&4!#fm$<NQ29f5!t6&OO2S<PQ;?!t2$!$]`%!#MK%<Q!#eui!$Yx2!#eK'!#[D+!#e%>=O1fHp+03Pp+03Tp+03dp+03mp+03nO!#;~$!#N{~!#N{fNO2S<RQ1y!#N~Ed!#N~Ae!#AI0hQ7N!#AI-!+JD0!vz,+01_!#AG&Z!#e/2!s8'!#AE~!#AE:!tI&!#AD~!#AD3Z!#br,Q;Q!s7/!#AB&[Q2?!sO1S<S!#cC%!sB2TO2S<T!#A-$2[Q<S!s+$TQ;W!sQ$[!#b{&[!#A-E!w~3!#A+&!vD'!#A'~!#A'I!#A1HD!s/&:g!s8'G!$4v$<UO3S<V!$4T&<W!sa&<W!#A/C<5f5!$3s5<7f2Q9U!#@L$X!#@Lp<?!#:%I!#?l$;1!#?l%YO3S<Z!#?l/S<[!$2G=!${GA!sr&!#?B&S<\!#?E$]!#?E\!#<x$^!sgZ8I!$4H$<_!tP[}Q:rO7S<`!#>Je9q!#>J%aQ8FQ<!%+#'<b!$'fe!$vp+<c!#>w~12W!s+$e!s+$f!}#B!$#6$5!#=v%0Q29f2!#=n%dO2S<e!$aP,6Q27Q<e!#>},fQ!#>f$!#?q$!s9$g!#>p$h!#>K$f<O2S<!'He&5!%d&%9f6!t2&jO2S<kQ:0Q!#>hx!s+$!#}S%!#>t-!$%A$!#5f+S<lQ2[!#X@/!#?&6!#;%+!#?3=!#9a$!#?3~!#?3_<RQ3>!#?$Eg!#?$Ah!#?$0lQ7MQ8!$^S$!#9u'!#U[-m!#w:$<n!$_&,!sR4!%C#$<oQ!$_B-<o!$^V%Q8~!s3,!$Xb&S<pQ91!s>'S<q!$_B/8~!t46l!t4%r!sX&s!#gs$<s!$|n0<tQ93Q!sL+u!$_k/!s~8m!s~%v!sX&w!#]9$<w!$`6/S<xQ95Q!sL+y!$_r+!+`4$!s{2n!s{%!$`F%!$`\+S<{Q96Q!s?&S<|!%C9,!tk7o!sn%}!sn%<}!sn,~!w'$!s?%S=0!sh;40!sh$=1!sO&2Q!$a[j!#>:7!$L4+;!s+$>Q9:O3S=3!#Xe,J!%@H-=4!si4j!$LK5!s/&!%A]1AO2S=5Q9PO3S=6!%AI0=7!t#&!s/,4!%AR3=8!#Y\=!#Y408!#Y4%8O2S=9O4S=:f4!#j^,=;!$L|1:mO4S=<!$dm~!$dmM:yQ;1O3S==!$de:!#Ajg:z!t[K5O3S=>!#ZJl!$FW+=!#C>A!tD&!#ZJ/=@!u~q9s!#@IGe!$zH$=A!#D\0=B!$O}?:rO7S=C!$L%[9rQ:tO7S=!#Z%C!$FbD!$F5~!xL%!%9K09`!%<V'!w$J;w!$IT%!%9+/=EO8O8S=F!#CK$S=GO!$mKfdi2o4__x!sX%o!#Cl5!#6PC!%8u-8O2S=HQ2?f8!#;,0=I!$n2/8f5O2S=JQ1nQ:5f9O2S=K!#8z'=L!#\k%=H!#CZ%8Q<jO2S=M!$EQ3!t@$NQ27Q=M!%#4+!$EW/f4Q2I!$F454!$EM79!%8L%>O2S=O!tN+22O2S=PQ29f9!#E,$=QO2S=R!up&!u9$SQ!$D}$!s3$T!#v,+8Q6!sS$UQ1nf9!#AP$!#v&&9!%}$$!sL$1aO2S=VO!$DwIS=W!#F5Q!$Dn-o!#FG4!%9'+J!%9'$=XQ2Ff!'KY+p,2sp!#F239!$D9$p,1S!%9?%D!%9?&+03ip+03j!$C|%CS=!$rd$!$rv~!$rv+!yK$Z!wD&[Q<!%],%;~Q1nQ=Z!w7&\O!#wv6l!#EQ0mQ7LQ<nQ<pQ<qQ<tQ<uQ<xQ<yQ<{Q<|Q<~Q!#@d$!#@A~!#@A/!#@3+A!s+$CQ9MO3S=]!#W~,I!#?K1^!#?B&^!#@UD!so,?Q!#@<3_!so'_!#@34`!#@37=;f2!#@23:lO4S=a!#Xp-6!$eI&=bO4S=c!#?w~!#?wM!#m;%oO2S=d!#@&%e!#@&~Q9s!$eF$!#<$G!#u>r=d!#=s'f!v=G=d!#AY%g!#AYl!tR+!#AVAg!#AV5h!vPC!#?3q!%O<$S=i!#=6&j!#=6h!#=-\=IQ!#<7&f:Q!%M[&:8f;O2S=k!%MT'!#:T$!#:$$9f7!#:{%lO2S=m!#;z39O2S=nQ27Q=m!#<]+=OQ=RQ=SQ!#;;'!#;1'!$Y$-9!$25$!#;#No!#;#v!%Ly%!#:tH!$T8+!%M:&D!#:y;!&|j$!#:y~=[!$3[-!#:X9m!#:X0nQ7K!%-V,!#Sw,<Q<mfT!%K\~!%K\0!&zA+p+03R!%Ka~!%Ka/=q!$|D~!$|D8Q!#=bF=5Q!${r'S=r!#<B&r!$/~Q7!#;w%sf2Q<6!$/w;4Q!$zp%!$/j,!#nAq:Q9j!#8B<<=Q9s!$us]!#9&E!$mF$;3Q9e!#N7+:r!$w6\z!#Q2%t!sgZ<:Q!$w\]<CQ:w!%eVa!#n#$!$s3%H!#rS$=u!v:'!t$B!#m],!tJW!%fF%!$G6'=v!#BRIEQ5JQ!tt+O!$qFm!#<F,!#o6<B012g!~3K!#<6$;?f!%c//5O2S=wf8!#Pp34f2O2O2f!&oj%=Hf<O2S=x!s3&>!s=+@!#<$'7!#Q6%yQ<OO2!#Rv%:<!#R\$z!$Z:%29f8!#=T%{!$nHW!$n<m!$n042\!#Pa%|!s4&!#N:$}!$0&8!#=%%8!$Dn%p,1K!#=7+fFp+03Ep+03Np+03Rp+03bp+03kp+03l!#=#%!#8v$!#9T~!#9T%~!%\l~!%\l<!$RR5!$R3[!#|$:]!#M1G!$#9&9e!#3d$>0O3S>1!#J$I!$>:95O6S>2!tNA!t2&!%]=T!s_&!%]=OR!#3:/!wM/!#H3$!}c'0Q<HO2S>3!#zt,3Q27Q>3!%]F4<dO2!%]C8R!|v/f0Q!#y3$!#E|,!#xt'O!&Q_$!%]O~!%]O4>4!$Zv~!$Zv,!$Zy;;tf1Q<5O4S>5!{]C!#eQI2O3S>6Q!$BB/>!#;jC:!#:s+!#SwW!%_41eO3S>8!tM+9!{0B8Q5J!sd,<;O3S>!%-L0!#;tL!w9,!z^'22O2!zc$S>;Q<g!#:g$f2Q1nf2f3O2S><O2S>=Q2?Q><!s=$Q29f4!#:#$>>O2S>!%uD6!#9b1f0!#N>3;!#8a-!#8&'O5S>!$%2~!$%2+!%OTPj!%OTXn!$hp3J!$hp0pQ7I!$@Z%<m!#3r&7!,]`&2@O2S>Af!#c^%1nQ<o!#>i$>BQ3!w>&012k!$i[kC!$i[2!&ny&!/:s&fO2S>C!$i[H;oQ4CQ3f!$>8%!sb%D!$iVb!$iF%H!sy,!&8p&!$iQ;>C!%P{4C!%P{'3f!%ON$>F!%P{9!u:$>D!%P{%!%Ppd>EQ5JQ!%PeD>F!%Pe,>GO@S>HQ:aQ;r!%P,&C!$kV'>IO2S>J!%P,~!%P,;Q!#G]7!$&i;F!$At$>K!#Rx&>L!sS=!#h|'5Q9GO3S>M!#ht'!$C/3!x$%}O2S>NQ!t,+!sM&!t38>M!tR+O!sE3>N!sE/P!sm'!s/+O!#j82!#ja'!y''!%Ov[!$mmB!#:p+5O3S>QQ8!$m{9!#DSf9!&XlA!tM&!#~l'>RO7Q:qO7S>S!tXq8IQ!%{;>!#V=E!&r&+>T!$$F$>U!#WU~!#WU$9pQ;1!&<>+>V!#Vr$>W!#W[]!#VrE!%NA[8IQ:{!#W<g!%J}+>X!#W1~!#W1'!%KG+>Y!su,!$'nU;!$'n1qO3S>Z!#7X'!}TE>Z!#EF%[Q!$vm2!s$5!#X?~!#X?,B012h!#7iM8bQ!$x1$1nf1Q>>O2!$x8,!%Im-<O!$&_+!%IY+Q<g!sH+!$'%1;<f;!#Y038f6O2S>\O2S>]f=O!$,P,:O2S>^f?!s:%:0fA!s0+CO!$&J,2O2S>_Q;DO2Q>^!#Y=%<O2S>`!$'6+:!$&r';!sB%a!#B>'>a!#G9$!sL$!$'O$O!%I+~!%I+W!#Yt1=XQ=|!$JX0!#oW/!#YT$8!%Hd%!#Y~/fAfGfWp!%H_F!#Gt$!$|h~!$|h-1nQ<m!&ao$>bg02g=S>cQ<mO1S>dO6!x:&!$'o$!$+;%iO2S>e!sZ&f!x@,e!y+&gQ!$}09p!#Hs0tQ7H!$Jc%<m!%/n,>!&_^%>i!$J[/<o!sJ/!u0$!$JS'>j!$JS,!s3+!$4w'>kQ91!s>'S>l!$JS5<r!t+/!$L,%>n!#F7$>n!$6D0>oQ93Q!sL+p!$JK5<v!sv/q!sP&r!vL%>r!$JC0>sQ95Q!sL+t!$JC2<z!ss/u!$J;3>vQ96Q!s?&S>w!$J;2<}!sf/x!sf%>x!sf,y!vc$!s?%S>z!s`,=1!s`/{!sG&|Q!$0hp!$Gu,!$Fw~!$FwO==Q;pO!&+[;!$>6j!s+$!$#~Z!$=a,Q=!'9h,Q!$=[,>}Q!$:=rQ!$92~!$923rO2S>~!$92$?0!$921>~!#iv$?1!#3x7t!#3x0uQ7G!#U[7!#3J%23O2S?2!t:$!#Ub&>BQ1nQ?!#<B&!#U_'>iQ>kQ>lQ>oQ>pQ>sQ>tQ>vQ>wQ>yQ!|R%!|7q!#ND2!$RE'!&o&%!$9v&BQ!%?=%[!}l$?3Q9DO3S?4!sM0?3Q=5O3Q9H!$9H/!t44!&n23!sn59FO3S?!$SV%?6!st0!#|nG!#|t2:lO4S?7!$S--!$S'1=bO4!#3/~!#3/M>Z!#3/?!t2:!#NqE!#JR8>V!#|uG!#I}f!#IPa!$N@$!#IBI!#I4$!$N&/O8O8S?!#I1~!#6dB!#>e$:9Q2?f7!#>A/!#6y/1nf3f4O2S?9!#7&,!$Mi$8!&CX,!#IC$!&^Y&3Q<!#cs&S?!#zb%:8f:!#H|&>]!&^8+f6!#B:$?;Q={O2S?<Q:9Q!$LI-7!&^6'8f9O2S?=!#Bw'?=!sc&>!sO%!t@%?!#H?S!#H,[!$8<$=|Q2[f8!#GZ<9!#qC-!$L-%p!$817!#G'$!#9ux>bQ!#Fw,?0Q!#Fa&>gQ!#9\9u!#9\0vQ7F!#8m~!#8m92hQ!$Ih,!$H~~!$H~O=e!#A~@!$B~~!$B~J>}Q!$@prQ!$?k~!$?k%?0!$?k-!z[:v!z[1wQ7E!$?k:>hfTQ=qQ=~Q!#z4~!#z4B!#y|D!#yA~!#yA3>8!{#$S?@!#^0&?A!sdA?@Q5JQ!#y3e!#xy2Q><!#NM,?BO2S?CQ2?Q?BQ!#xlFQ!#xA~!#xA[r!#xAXw!#xA3D!#xA0{Q7CQ8z!#Rb&m!'N[$?D!'^%$?E!#R'$?F!#Vd+!sP&o!%o2$!sM%GQ!#Vg-?G!#Vg,!s3+!#N''?HQ91!s>'S?I!#Vg2!#Vj+!t/,J!sS&K!#Vj$?K!#Vj0?LQ93Q!sL+M!#Vj2!#Vm+!sy,N!sS&O!~{%?O!#Vm0?PQ95Q!sL+Q!#Vm/!sv&z!sv/R!#Vp3?SQ96Q!s?&S?T!#Vp/!#Vs+!w7$U!sl&V!sl%?V!sl,W!vr$!s?%S?X!sf0=1!sf&Y!sf&Z!sM&[!sM$z!#BX$!$zU21!|%%\!sb&]!sb&^!'Bg+2A!'Bg$?_O1S?`!#CM-!ss32!ss%a!ss&b!xy&2A!u,$b!%F6%!xy$!s3%S?c!x|/d!x|$!sA'eQ8<!#\e2!tB5!#Dk%!t?$f!s`&g!y1&g!t@&!t-'h!y1$!sL'iQ2?!uT&2S?j!y<&2A!t9<4!uU%!'o9%?l!sn&m!yL&m!yL2n!yL$!sL'oQ?_!#];/!t-55!uA-p!s]$!yY0q!yY$!s?%S?r!sv,!t~;6!sv-s!sv%?s!sv,t!w\$!s?%S?u!sp?7!up%!|C%S?w!sZ&xQ!#BnW!#?GA!#;/+_!'Em$g^S?y!#SK&!%$~$<!s+$=!'Xg<!s%~!s%N!'Y=d!s$CS?!0J$$?{O1S?|!s=&2Q9DO3!#X58?|O1S?}O2S?~Q9FO3!#W?&~Q=5!#W2$S@0Q!w8,!#Xt1!uR%!0_6-!s/5!12X&@!tz1@2O1S@3!ts,OO3S@4!xI:1!t4-!s/J!s%z!1I8?!s$?S@5!s/'6!s/'7!sS=8!|u$@9!$+`%6!s4$:O3S@;!wS9!sX'<!sX'0O2S@=O3S@>!vt0@9Q>NO3S@?!so:!#AY$@@Q:fO3S@A!xk@!wZP2Q!u{,B!ur;!s$+2S@CQ9:!z{,!~N7!um$1S@D!y\%?!{Q2@<Q9N!{>+@C!&Yi%O3S@E!$/6/?yQ9O!{P-!vb%3O2S@F!s:&@!#al&@=!sL05~O2S@G!vE1CQ:j!tZ,D!s=,=5O3S@HO3S@I!tN4!#ar+!wZ2D!|3-J!sJ&!%Nj'!t^,!#b5&@G!~Q82;O2!xD$Q?4O3S@KO!#cF-!s$,!#cP2!t/+!$4b'!$vi+!uN'!wA%!'RC1@!$4?&!s/+!#7d;1!s%K!|D=!xx%M!yQ%NQ!{c%O!vp:!sM&P!vJ$S@Q!te0@N!{c&R!sd0@P!zN0!{wA!uAG!{k>S@S!s5-2S@TQ9M!{D3P!#7\-@TQ9G!{B%U!{@D2O2S@V!xN3!{++>N!xN4:O3S@W!s='!'X8,:gO3S@XO3S@Y!{8C@P!{'&Z!y_'g!sF0?3Q>!}f,?3!}t$S@[!ze6!$:92!#jCK;!%>U%9O2S@\O4S@]!%>U/@^!$}|'!s_9;O2O4S@_f;!$hU-f1!tBF:!sa%`f5!$i?&!sN16!s6&=9!t'1S@a!$iaGC!#T_UEQ5JQ!&7<+@b!#UVB9ZQ:uO7O8S@c!#^GZ!'Y#U;hQ!'Xz1@d!#_5O=Q8_O!'Xd+!%[K&!%%O&3XO2S@eO3!'Xg$@f!#nPK!u[;!']xl1vO2S@g!wj+h!saA@g!']x4@i!#c;~2hQ9Y!vy-bQ@g!$>M'O8S@j!tLC!%CVr:wQ!%BsA!uD@!%Cg%!$_~7!tn;!tW:{!s@<~!xpB!s+$2GO2Q9]Q;3!tZ-S@k!t]Z!'X9<AO6O7S@l!#h0+F!$=[yoi2p4__x9!s4$pi2q5__x1!%j|$qi2r!s5$!+86$r!s+$!%_^Z!s%5!#VH$=Sf<!#TN'@mQ?_Q!'Tk'@n!$+J0!&]z%29Q2Af<O2S@of:!#WS,@p!%D0/!sH$qQ2?f<!#\~0@r!#uR'f<!sx&4If4O2S@sf=!sx/t!$?D%!$=v$1nf:!#tl$@u!%-N3:!#Vr$@u!%D&2A!#uW+IO2S@v!sa46!sa&v!'U\-fCQ2=fD!tv&=f:!0v+$S@wQ!$@W-<!'V~$fFO2S@x!t9&;!#v,$@yQ29f<!$_#$@zO2S@{Q@qQ!$@/-;!$,m$@|Q1nf<!%D?0<!$@K+!#vq$@}O!$@2d!#n[Zp!s+$q!s+$!1QS$!%d%>3l!#Zy&Vp+04@O!0z//S@~!sE'N!sE+!0zj+SA0Q2F!%J[$2AO2SA1f9f!s4$:!sU+!%1i?@!%E_,@!%E_%EfK!&bp$Ap+03Jp+040p+041!#xb%!#hN$!#iP$!#pq5i2s!'WN%!%-k$si2t!s7&!'JM$!,0/$Mi2u2r!#q;$ui2v2q!s2%vi2w2H!'Xt$wi2x2H!#3:$xi2y2H!#3L$yi2z2H!$lr$zi2{2H!t$%{!s+$!$4kXyO2SA!$3W$SA3!$4k1A!#~|%A4O!#rX6{!#j?0|Q7B!$4k;?G!$4k$A5!$4k5A5!$4k2?FQ?HQ?IQ?LQ?MQ?PQ?QQ?SQ?TQ?WQ!#fG$!#e~$?^Q?dQ?eQ?hQ?iQ?nQ?oQ?qQ?rQ?tQ!#`4$!#_^ZQ!#5w=!#Ng1!#UW1@<!#R8/!s:%@!#Kb4!#M-+!#UO$!#L<&2SA6!#TV4A6!$5i%!sv%C!#L8%!#L3:!#Kn'!#QG:?3!t`/?4Q@X!#Ka<!#SX4!%d9'@!#V}3>!#Kg%!ua456O2SA7!#Sf$!uR07!uf%!#L4&O!#L:6!w:1!$aR+M!sb$SA8O3!#Mb,!#R3'!#Zb'N!vP+!t#&!$8NW9!$8N$A9!$8N1!sR9@\O4SA:f9!#LuK9Q=9O4SA;!%~X/!%L[$!#LL[!#KwHr!#I?]!#K-P>Z!#K-'!#JbM!#HmD!#GiD!#GGQtQ>R!#GG\!$dB%!#GGe>V!$`z0?!#EIw!s+$p!#D{5!#5jF!#Dc$:9f:!$9}'!#DT-?9!#DT1:O2!$9v/!#DN$>^Q2?f:!$:m8f:Q1nQ@sf;!$:V3>!#AN%5!#D3$A<!#CP,=wQ27QA<!'r#8:f8O2SA=O2!%6I&!%`O$:!#Bz$A>O2Q=SQ!&~7,f9!$:m':f!sJ$?!#Bv&QA?!$\$'9!#<-%@!#Bw_!#BkZ!%`A6[Q!#Ac&!$;-<!#Av-!#AU-!#AN8!%6<-!$3A:s!s+$!#A8%!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#@fN!$;\0A3!$;\-!#@M9|!#@M0}Q7A!#?^~!#?^M!#x>OQ?yQ!#t,-!#r}'!#oj'!#oA'!#o31@C!#<u4@@!#f;$!#lg@!#l\>!#>'$C!#>?-:fQ!#l5>!#?@5!#@,&!#?@,>NQ!#kQB!tn,!#>9&!#i$'!#hr2T!#B~5P!#?h%!#g>=!#g3=!uo+!vr-:jQ!#fl>!#f^=@=!#AB,!#A<6!#n5F@W!#n&3AA!sf&AA!#gAG!#fe,@_f;Q:l!#@M5@`!#@81!#e^H!#dF[!#cXQe!#?P~!#?Pmw!'LeB!#b7@f!#?PS!%d'D!#^~D!#^G-i!#^Gz!#?|,q!s+$!#^,r@mQ@pQ@rQ!#\B&f@!#?4'2aO2SAB!#?44B!#\:1!'=}%1nf;Q=QO2SAC!#\;3;!#:4$AC!sb,@wQ@xQ!#[B1!#[8'!%dF-<!%dF$!#[-~!#[-t@~QA0Q2_Q!#ZDZ!%e/+!#?r+G!#?t$!#ZIX!s+$!#?y~!#?y$!#?q'!$Lr,!#?q9}!#?q0~Q7@!#Y@%?D!z`$!$F&<m!$F&%20f!,,6$!$F%9!$:X%!&AK$1k!&AC-!s-$k!$N3:?D!$N3~!$N3~!$N3~>8Q8_O3SAD!#st&AE!sdAAD!$N3~MO2SAFO2SAGQ2?QAF!$N-~!$N-W?EQ;Q!{6$A!%?B~!%?B2Q!#8>7!$m[:=5!$&X$AH!#Ag'I!$o>5!'hF<N!%kn,AJ!#BJ&I!&%23AK!#\]8U!%k`2?7!#[@'SAL!%ZTqIQ!&Yv>>TQ!&YI%AM!#W[Y!#@@@!%:x,<BQ!+P8-AN!&Z%$AO!tGZ:z!&Z%$AP!sgZ8I!%=m$AQ!tP[}!%=3$AR!sgC!#\/@!%Vd$!&Z\'AS!#5<N!sH9!&?`-!#5^VEQ8FQ!#5P,T!#5PF!$/b'O!%kl~!%kl2!~hD!#C@$!'A,$!&[z&3!#[>%UO2SAV!#CJ30O2SAWQ27QAV!&\,+AX!#\B/5f!#x_$AY!#\K$ZQ!%kr$:O2SA[Q2=Q<Gf<O2SA\!s@$Sf>O2SA]Q!$pI'!$T8'!$p1$!#81$^O2SA_Q2?QA^!$Ss/!#C}{!#Ce5!%9,1!&\V-!#\D<!%ZE-!%k_I!#9i$!#:;~!#:;$3O6!$aEMy!$aEX~!$aE3?!$aE/73Q7>!#v>83J!#wG%`!#v6,3!+-\%012kQ8zQ1!&[7$SAa!%9L,sQ!$aS-!sI+b!$[[$!s6+!$[[-AdQ91!sA,e!$aY/AcO2!z;$c!$';0AfQ93!s[,g!$a;/!s[%7QAc!$ZO0AhQ95!s[,i!$`2+Ab!$Z#-AjQ96!sN,k!sN-cQ1!$YW+AlQAb!s=&!&AP~!&AP5!&AB/!#Yr$H!%-8,!#>P'm!#>P&m!sz4!&AM?!s/&!#\Q&!$Ef$P!t,4n!t,'n!$C>[7Q=9O4!%-X~!%-Xl!+@I+rO2SAoO!$wl2SAp!tWD!&AaR>R!&AaI!+kED!%Tf,?!#Y+z!%<c_f8!vy$!%<],!#Xl%:Q?:O2Q!&=t9!}]$q!#Y#-n!~^$q!#q589f7O!'q7'7Q=yQ=Q!&$K-:O2SAr!#5e%!&>/%!s;%s!#q'+s!#q'$!&>2L!#;Y]!&>/;!%+q'!#;O>!%+u6!&Q};!xh$!%+w~!%+w&!$21'71O2SAt!#9h%u!#pW-1nQAt!#u%%v!#Wo673!#;'/74Q7=QAaQAdQAeQAfQAgQAhQAiQAjQAkQ!#7Xs!#NM2!#68'!&k<'NO3SAw!s=&?5!#7K'!#O58D!#O>+!%>6$!%>4N<7!#j5/!+7z1V!#6E~!#6EPeQ!#6:5!#67p<?!$JFB9d!$%S]9r!&>N$!sd'!&cL$O!'#ln!z1;!#AU$;?Q2?f5!$$C8Q1nf3!#6H$!%;{$6!$$K37!#6<%3!%]v2:8!&8$56!+$A%!$El%:<f6!'XD-!$;j$Q:4!#g`'6!$Cr'!$;q-!#5ia!#5W6!&`V$!%xf'!&`9,!+rP/=!wK$!%3B~Au!$?s-!#4]94!#4]05Q7<!#4]~!#4]32!+[Ys!#A#,!+ZM~!+ZMHr!+ZM~!+ZM|Au!#ky/!yQ95!yQ16Q7;!+Z26s!+Z2~!+Z2~!+Z27AoO3SAx!#[?'y!#[?Ax!+Z2arO2SAzO2SA{Q2?QAz!+Z2~!+Z2m71!#UzW76!#Uz3:!#Uz0!,}<'!'f0/!0nL+!'`m$!s0'p+01^!'Kg&!sE,!'Kh'!,R1&!'Ki~!'Ki:>p!'f0~!'f09!uz+!'Kk'!s8-!'f00!s?'O2SA|Q2?!sc2SA}!#=&$!sC4TO2SA~!'L$$A|QA}!s+$~Q;W!s/$|!'L$%A|!'L$E!xA5!'L&&!tm,!'L'~!'L'?!#3uB!#:?8;!$/\+!+#{O?f0!$ZK$B0O2Q!+#e3!yf%=!&=X$lO!+#f~!+#fe<RQ1r!'?\D78!'?\@79O4eg02hJSB1!#3%$O2O6!s$eg02hkSB2!t;/3!-2p$JQ7ZO3O4SB3eQB3g02j2!tI$!th'lQ8rO!-4;&79!s^'!-3P&!-3b'!-47'!-4T'!-4q+!-5_'!-5q'!-6F&!-6c+{!sS4!-82'!-8_&!-8|+!u5+p!s\4!-:q'!-;F&!-;c+h!s/'!-=#&!-=Z'!se,!->?'!->b&!-?\+Y!sS4!-A1'T!sA4J!#8$&!#`c+!s$]SB4f0O4Q!x0+lQ8rQB4O4SB5eQB5g02k@SB6Q!-K[$!-KX$o!39X&MQ1NO3O2SB7Q!1d<&!sO8Z!sO+8Q1bO3SB9!sR<f!sR+:!3X5,SB;!sX53NO2SB<!3?s$B=!sG6=O2SB>!|\$k!sm%?!tG<m!tG+@Q1tO3SBA!sR<w!sR+BQ1{O3SBC!sR<~!sR+DQ26O3SBEQ7nO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2p+03eQB6QB9QBKp+03d!s4$;QB!t,$c!s4$=QBIp+03b!s4$?QBHp+03a!s4$AQBGp+03`!s4$CQBFp+03_!s4$EQ7np+03^Q1NO4!s$1!u?,B7Q1PQ!,jV'o!,jVel!,jV@l!,jVHBLQ6[O2O1!z2/B8!t|&BLQ6GQ1aO1SBM!sL4:!sL-N!sD4<!sD-F!sD4>!t01!,k<$!sI1@!sI,70!sD4B!sg-V!sD4D!sD,5xQ6WQBMO2SB!tt'7nO2!s$1SBOeQBOeg02k[QBL!{\&_Q5S!+EW$lcSBPO2SBQQ!-tf$BPQ1MQ6[O4Q3_Q!s=0ZQBM!s=6fQ6N!s=6gQ6F!s=6j!-DM+!sB4mQ70!s=6wQ6V!s=6~QB!tF$`QBQ!#5D4SBRO3SBSeQBSQB6Q2=!$qa$!zU$1LQ?{O1SBTO2SBU!#Xc%!#{m'VO2SBVQ2?Q1VQ!sJ%WO2SB!#}/$=Q3e!so$!{3&56O2SBYO2SBZ!sn'!+Lp0!si%[O2SB\!t80!{Y%!'R>$B]Q!+'8'm!s[+^O2SB_!s['!'iR0!sH%`O2SBa!s}1>!s}-b!#E,+mO1Q?}O2SBcO2SBd!#3l%eO2SBfO2SBgO2SBhO2SBiO2!vT$FQBU!#D:~>Q!,I;7eO!&|X~!&|X,!$8P~!$8P%Q2!+Icn!,GGA!+<}$!+IP+BjO7SBk!#fDIH!&W-+!ys%!,Kb&SBm!#[HG=!#Zp&!,FK%:K!+I6$B!z#$o!+I0$!t%%p!#Z\3=f0!,Eq%!xq~!xq5O4QB6QBXQBi!s/$VQBW!$>W~!$>WX?Q<U!#mL3SBq!#mM=!#|x&4Q9TO4!$=f7!%?Z-Br!zRZ!$<JK!&gR&Bs!ym&!$<J$B!'$8C!$<'[<:!$<'$Bu!sg[C!$<'$B!$:jC!'o4D!&+vD!'#SM8FQ;!&k9&!$:c~!$:cP!#mr-0f1O2O2f7O2SBwQ!$qG$9O2SBx!s3&;O2SBy!s3&=O2SBzQ27Q?;Q=lO2SB{Q:9Q:!#=,'Qf7!+na$B|!#}0Q!$9]x!$V4,!'o>5>!%1Q&2spp+03Hp+03Qp+03Up+03ep+03np+03o!#o1%!#h^-!#;8~!#;8~!#;8~!#;89!#h$$!#;8'O7SB}!|TI;8Q5JQ!#;&'!#;#Vf0!3qP&B~Q2?Q1Qf1!zb%C0QB!+a/0!#;',B!y++i!#;+~!#;+5ZQBhQB6Q3eQBY!#C_~!#C_/3g!&qd'!/L{$!tb$!{Q~!{Q~!{Q~!{QI!&r{'!'+iJ!#C]%I!{Na3f!#~|$?f!+`g$!{@83e!xW~!xW=!{C&\QBgQB6Q2_QB[!#K|~!#K|0!-\B0Q!{D~!{D~!{D~!{D,;fO7SC1!zu+!#JtV;kO2SC2Q!#J_:_!wT~!wT>!zA&_QBf!s/$]QB^p+03^!#Ji~!#Ji/Q!#J`A!$99,<UO3SC!$9c:=5QC!$9X?!+VDD!+RxD!+R>D!+QwD!+PxD!+P=,Bm!#GIg!$-DH<JQ<KQ<LQ<MQ<P!$78$BTO2SC4!#F'c!$5D2!+N2Q>O1fI!#Eb6!$5b/!|8~!|8&aQBeQB6Q2[QB`!#7S~!#7S0!'Z00U!#7S~!#7S~!#7S5!~gLNQ!+Hp+C!#v;$>QC5!~I9!+HAC!+E|D!+E][:}Q!-<:F!#T$O!~exB!#R|B!+Bq$!~k%;?Q!~ds!s+$!#Q]&cQ!+AlE>!$Ob-!~m,!#QL,!+Yt~!+Yt,!~m'dQ7n!s/$bQBc!~m~!~m2!#j9%!v-%AO2!s5,p+03m!#CR~!#CR~!#CR~!#CR&i!#KFQHQ2hQ?}O2!#KN[B0!#KG&?}!#Sa:!#og+4>O1!x?~!x?AO4!#|#3!#qY-g02mkSC6!#|#$40!#|#em!#|#@m!#|#HC7Q6BO2SC8!w1$QC8QBTO2!#ux1C6QC7Q6CO2SC9!sO&9!sO>DO2SC:!sO&:Q56!sO;EO2SC;!sO&;!sx>cO2SC<!sO&<!sO>fO2SC=!sO&=!sO=77O2SC>!sO&>!zg%2!#|A3SC?eQC?eg02noQC!+EP$S!'GI$O2SC@Q5V!'GW%6BQBTO4SCAQ3_Q!s@0C!s@&B!s@4DQ56O4SCC!s@4E!sZ&D!s@4c!s@&E!s@4f!s@&F!s@377Q?}O4SCGQ3`QC@O1SCH!#|/1CIO2SCJeQCJQ1NQ7neQ7neg0308!zu&1!zufn!zuAn!zuHQCHO2SCKeQCKQB6g031ASCL!$3z$40!t}&2!t}fo!t}Ao!|tJMQ5Vg032ISCNQ3]Q6MQ!/Sc$6QO3SCOQ3bO4SCPO4SCQQ2=Q!uC-!sc$Q!s^&S!sP&RO4SCS!sP?R!sP&!y#$U!sP?X!sP&VO4SCW!sP?^!sP&XO4SCY!sP?a!sP&ZO4SC[!sP?k!sP&\O4SC]!sP?o!sP&^O4SC_!sP?s!sP&`O4SCa!sP?z!sP&!s'$c!sP>72!sP&dO4SCe!wjA5NO4SCfO4SCg!sP?M!/T?%1LQ3PO1SChO3SCi!sf&jO4SCk!sfBiQ1k!&cA'3SCl!sc&mO4SCn!scE!'WO%1MO3SCo!sc&pO4SCq!scEMQ22O3SCr!s^&!{R$t!$,=$CuO2SCvO2SCwO2SCxO2SCyO2SCzO2SC{O2SC|O2SC}O2SC~O2SD0O2SD1O2SD2O2SD3!$,j%7Q1kQ3UO!$q%&3T!$bE$2AO2!#B#6^Q!4SX%!sa'SO2SD4!/C^+3!,Nb1!#BZ&!#BN-!#Bf-!#NYVQ!#NM+!#Bc1!#}I6!&>#23!'fu$D5!-qL7;tO4SD6O!&>/z!$Yp'=dQ8h!+#L+!#N4A!s}G!,Pd-!4na&O3SD7!t24IO8SD8!$l}E!#F08=fQ>2!&7;\!,tp;6O6SD9!#G1K!+n2$!'&[&SD:!#Q@W!'qI62!'i9$kQ;!/NO%<g!{4%SD;!{=&!%7R$4!#A6$<G!&2/&1k!$m-%aO!$kT:!#QD6!'q_+!#Q+$!#P~/3Tf>p!+kM&hO!&+>$!$Re~!$Re+Mg033OSD<Q3S!#Mn~!#Mn_!#i{,!yGAiQ8F!%?Y,!#MJNC!$q'&1!,JN$D=Q2A!#MN:!#jU0SO3SD!#UW~!#UW-2O!$^-,!$cA$CMQ6IO2SD?!$t0'7Q1nQD?!#89+O2eg034eSD@QCMQCOO2eQ3]p-0Q5Y!#:6%CPO3g035jSDA!#:W/Q!sG-SDBO4Q!sl%DBO2n010!s#$20101eQCQeQB6QCSQD3QB6QD!/Vm$!2JY,4!&qx'DC!#Ty~!#Ty`L!#4RN!/=b+DD!z4ISDE!tj&!/SS&QD=O2SDF!z05SDG!#v84S!#TK~!#TK-SDH!~w~!~w~!~w/!$oq&9z!+d+$!&TA+DI!#3,Z!{--J!w{5Q!~p~!~p1!~n8FO2SDK!#4y%L!~q,K!u,,O2SDMe!~%&6S!~o7RO3Q!~j;RO3SDN!~j,N!~j6S!~j%UQD!#Ec-F!#Ec+E!#Ec@!#E0W7^!4u/&!t?'?O2SDO!#FA,E!#FA1!#x|O!#EiF4!s65UO4!+Ga=<5O4f4Q;tO4O4SDP!#Es~!tN$p!+mR/!|T'!#Db`!#Ca/!#mt:@!#oF]d!ty/!#D<%SDQ!#n[Y!#z<F!#DS$|O2SDRQ!#DJ-!s@$f4O2SDSf!1[h%DS!+C&&DSf9!#D^-4!#D^;SDT!#Dg?T!#Dm-!s+$!#zeE3Ef5!#E#'X!#E+$;!v0$!#E+~!#E+,QD<Q3?!#9-~!#9-_!$TRJ:N!#E#\BoQ27Q;|!#Du=!$T,'gO3SDU!sq$!#Dp~!#Dp?PO2SDV!#Dp1V!#Dp/!#8z&R!#8z6T!#8z=TO3SDW!#8z+W!#8z5U!#8z$WQD1!#8z+25!tZ+24!#8zu!yoA!#8;;!#7^&!s632!#7g%!#7d~!#7d%:T!#7do:}Q8]!#6\3!#6UK=!#67,!#5J&1!-e4$DXO2SDY!#6;/<gf3!#5u-2!#5u8!#5f0!|A$K!#}7$4f?!|F%!+Er~!+Er+MQD<Q1z!#4~~!#4~~!#4~+V!#4~bDX!#4~9Q!#4n~!#4nFWO2SDZ!#4n1Z!#4n7X!#4n6V!#4n=VO3SD[!#4n+[!#4n5W!#4n$YQD0!#4n+;J!tZ+1V!-CQ$!#4n@!$4O~!$4O$!s%%!$cR,!$biD!$ajf!$aKD!$a+~!$a+[!&'?'!$a+~!$a+OBwQBxQByQBzQ!$`C2nQB|!-J9%!#E@4!s+>!#EO<!$`A|@!$`A1Jp!++k&Wp+03g!}=$p!&7F,!#3B$!$2|~!$2|~!$2|d!$_PK9!#83]~!#4\%C0!#4\+!#F;8!$_=+k!$2F~!$2F1!#8G5[O2SD\!{]&!#8G&\!u5,!#8G,^!#8G6X!#8G=XO3SD]!#8G+]!#8G5Y!#8G$[QC~QB6QDOQ27Q>A!#87~!#87-Q!#cf~!#cf%!+>}+!ycO8OQDR!yS9K!#Lh/!%TO$!~8~!~8~!~8h!#CEI!+DC$!#QE_z!#CE~!#CEG!}z8NO2SD_!'$8/QD_!0CT%!}z1a!}z7Z!}z>ZO3SD`!}z,`!}z6[!}z%]QC}!#CC+!&yz$<}!&yz$Da!#E21a!$&#B?a!#bd-?a!0F\1?!0L&$!$&+~!$&+$!#?:D!$Qn5!+0U'N!/%A/D!%G2$!/%A$!$Qy+SDc!#d>79U!,B435Q=9!#ck$d!#SF'=a!&@=+De!#SD~Q2hQ:y!+Mf$Df!#SGW!%oh8AP!#dG;?!&ux$!$&,Z!uN@!&AD2!,,m+SDgQ:t!tD\=fQ:uO7SDh!sgZ:z!,,2G!#W6<!+UZF!#J0q!#gz+!&]',SDj!#Ihk!&&|6B!,+GZ2!#Yc,6f2O2SDkO2!#Y_+8bQ!%++%;!+0N+!%sT,3O!/gn'=Q>^f>O2SDl!s3&@!s=+BO2!,Av+!t?%A@!#K#Q000SDm!#K6W!&&U5!s+$!,+?>=|Q!,+%A!#KS1A!&'2&!,n<54AO1O2SDnQ23O2f>fLp+03K!#j~1!#Kp$+042!#Ku%!#;T$!#k6~!#k61<}!#VU~!#VU2!zT6!#99'C!#8{&!%L+$>QDo!#8{0p!#8{7<5!&%d-SDq!-,n-5!-,n&Dr!$dS~!$dS&!-&kD!-&LD!&N3,!#7j?>8!#C]1O!$daxB!&i[E!$dj%hQ<iQ<!-k$$nf5f6O2SDs!#Dj0!s+;!~;C!&fx>!}{+!$e+E!'#W/K!#V<6O?SD!&f&$!#bt~!#bt?jO2SDu!#Dh1u!#bt7k!#FW6\!#FW=\O3SDv!#FW+v!#FW5]!#FW$_QC|!&JD&}!xY$!&Qt+Q=!,&f%!t^%!y=$k!#G++<}O2SDw!sR&<}!sR,SDx!#3x~!#3x5!#;Q;!#4%':k!$|T-AJ!#3~0y!#3~'!&^Su!,Jy>>T!,Jy%SDz!#AHYAN!%GD$D{!#@_C!,J'Z8I!#Cz%|!#C<]wO7SD}!#5rM!sH:!&]#O!#IrE!,4b+D~!#fL0!#fN~!#6s%B!,I#T8N!$+{&AW!&7s$SE0!s5$Yf:O2SE1Q!,Hc$<Gf>O2SE!sR$=Sf@O2SE3!&[X,!#Q5$=O2SE4!#C<R!#7vE!,HF\!#C,0p!&F~?!#8<4!#gWCESE!#xm~!#xm,SE6!#BZ~!#BZE!#B1,!#AW~!#AW~!#AW<!+EH+2!$B]2E!#Ae~!#AeXQDs!#;j+!#Ad|Q!#@i~!#@i/4!#>7%1kO2SE8Q>cQ<}O1SE9!52l$!#A&2iO2SE:!sU&;O2SE<!v8&E:!#>|,E=!#A3,o!#A36^!#A3=^O3SE>!#A3'E>!#A35_!#A3$aQC{!#`d2>x!#`d$E!$RR1E?!$3+^^Q1nQ?!+u:-E@!#a:-E@!#a:1!+<u79!s`%A!sm/B!#ab7!#aD{!#`],!#_v~!#_v$DfQ;p!$4<A!#Yz~!#YziQD!$lz+2!#Y~-!#XG~!#XGpDn!u8,!#X<$9!#X<~!#X<^>x!#<`~!#<`~!#<`~!#<`j?@!#<U1CO8SED!#<X~!#<XY!#5z,E!#<`~!#<`~!#<`2SEF!#VN:rO2SEG!#:R1G!#VN7s!#<A6`!#<A=`O3SEH!#<A+H!#<A5a!#<A$cQCz!#<A2?V!#<A%I!tm2I!tm,SEJ!$HJvg036nSEK!#<>8=!y5%L!'%C$EM!#=s$!#=$%MO2Q8?!s4&!+Rw:?O!+Si&!#Xs'!#<u,!#3:,Q7^!sk<@!sk1SEN!#>Y/N!1@K2!sm:B!sm3O!w=&P!{b2!#:`Mh!#w{,!#f/$bQ!%K#6!#ed$!#w_,A9!+;,5A:!%<2%!#>v|!s2$1]!%@,'SEQ!#>v8!#@A|8_!$}2n!#6i'!sr+EQO8!-Ufu:rO7SER!#zK>!/x/^Dg!-#6^=f!#y&G!/u_D!/tP,Di!#[2w!'nr<B!#Dz^hQ=H!$RI,!#6]&1nf7f3!~V&!#4`$;!&dF/!&|>&H!'UB$=Q=N!-Od57f4O!/n3,;@f@O2Q;AQ!/mc$>_QA>O2SESQ>^QAr!tN+f:!%$>>!s+M!#F}Tp!#=%@!s+$!#G'8EO!#G-NB!#G-%EPf1f4fMp+03Lp!%_Z&Yp!&|Q%42p+043!#Fs%!#=W$!#Fs~!#Fs+!zp%MQ8z!+m0&!'6o+?ZQ!'6o-!+m%%O2Q?[!'u>-1!s@'!+q65!+m%&ET!'5F$EUO2Q2?QEU!&tK093Q!sI&!+q$2?!'7C$SEV!#:r$EVQ!0M12!sI&!+pg/?g!s:%!0M90!s<'!+pN-?!,J7$Q?m!sP+20!s<+2!+p2&!+jr&!s<+z!+it&Q!+o='?w!vO&!+nr%!+i`$O2Q?x!vO2!s@%!+naG!+`3$EW!#?M%!$X7$SEY!vg&Y!#>y/!vg$!sI%Q!+nS4EA!sk&Z!sk&[!vr&[!vr4!sI&!+n5D!4MD$E!+ra%E!x^%!w=2!s<'!+n2C;!ss%^!ss&_!tu&`QE_!wc/!s?&!sp?<!sp%a!#@`-bQ!&u~TQ!#@Y1!%p/-!s/%!+2`49G!':o,SEc!%pS1!$:08!#A9$6!&<>-!s20!sU1D5!sO;O!+/z|!-,nB!1/K$!'M1/!#AgY!+ReD@hQD9!t0G!'o?,!u3Ax!$%d5!#=kQ!%=%9!~D$f4Q2?f!#I_0!#6/%DSf!&&&'!++J+!0xJ,3O2f5!#3H,27!%=C$!#Ln'!#;\K!%=F,?f!1=~%=Hf?f8f@f=fDfE!%==/!'h>~!'h>@EJeQEJe!#Qd8yO2SEd!#Ou1d!#Qd7z!#Qd6b!#Qd=bO3SEe!#Qd+e!#Qd5c!#Qd$eQCy!%+n,K!tZ%A`!#4K$!$rj~!#Oy%!6z;%!v>'s!#OQ-3J!#Nv9Q!#DD-!$O{2!%'h~!%'h'Ao!#elB!%%q~!#ER&1!&}h$Ef!#e&/!%%+vJf1p!%%+~!%%+F1s!$Ve~!$Ve~!$Ve'A!$VecEf!#6+0!xQ'!$s+~!$s+G71O2SEg!#5$1g!#5$672!#5$6d!#5$=dO3SEh!#5$+h!#5$5e!#5$$gQCxQ!&co$D4QDCO!#IG&!25o$2SEiQ!2^l%37_SEj!t@+3Z!&y4$5NO3SEk!$bA~!$bA$!z&Y!0$-DDDQDI!ytEQ2hQ!0#2$DFQDJ!yk1!0#$1SO!&~@~!&~@+MQB6QEiQEk!v84!#DM%!v=+!#7U@!$Tk$z!#7J&!v#:QEi!-6G&g038_SEl!x},SQ4FQ!%H1~!%H1~!%H14iQ5KO3SEm!#41USEn!tu&!%H4&QD=!#R3%o!#4?9SEp!%H8~!%H8/Q54g039nSEq!-@/+!%FK&!%g1%!t|%r!-=`+EqQ2fQ27g03:HSEs!-@47!06P'!zNa;pQ8F!+tI+!zN=r!zN'SEtO4SEuQ!2iN'3SQ!2i9,1nQ3SQ;NO2SEvO2O2fTf1g03:jSEw!sX-ZQ1<f1O2SExO2SEyQ2?QExQEvO2SE!7Fb%!s<+!s{%!vH%{O2O2SE|Q;VQEyQEz!sM3!'5u,4IO1SE}O2SE~O2Q;XQEyO1!'6K@ExQEx!'6=%!tj$F0QEvQE~!0<|81nQ!0<|C!sJ$Q2!0<|61n!0<|8SF1Q3S!vH$!-Ea$SO2SF2Q;NQE}Q;_OBSF3O<O6f0O4QE|!#8b~!#8b&!~l6!-Z~E!$ciU!%_|$!0gKJeQ5JQEm!#Ry'!#9}B!tIAH!tI0SF4!tLG!1px,!#H,HSF5!yY'!#fk$k!0WP$?f1Q1nQ8!1i8%F!&'P+7f1f2O2SF7!#RK$8d!#f\/!#Gy'SF8f0!|m&CO2SF9!#;w'!0,d~!0,d0i2|3Hx!#38$|!{?&!2te%O8!&0{&DM!~B$!#A,%Q!#A$,1PQDLO1g03;QSF:Q1QQ4M!+@1$1!#A?%!#C>%!#Bv/6SO4!#CF4f!#CF=fO3SF;!#CF'F;!#CF5g!#CF$kQCw!#CF%!2C@%!-RP$Ch!#Dv'!#ET&y!s;$SF<!uP6{!#CR,F=!#CR~!#CR^!$P<<Bj!|oc!%#E$!1'6'F>!#>dG!08Q&!vx%?!$DC1!#E'H!$XP$Bn!wp%DY!x4%f1!x2/!#EB0!%$B+!#E=~!#E=1F<QF=!#=m`:TQ8FQF?!#=mBF<!#=m&Q!#E8,!07@$!%-F~!%-FiF>!#DUIF!t='8OQDY!#DB5FAQ!%,j~!%,j~!%,j~!%,j7!$|A%V!#I-$FB!#I-VFC!#V</1nQDX!#;9%D!#I-:FE!#VJ~!#VJ/Q!#F^-1z!#F^11z!#F^$FFO2O2p!5aD$Q!#F\'1z!#Df%G!#Em%FFO2SFH!#3}$!s<+!so%!uj%IO2O2SFJQ;VQFGQFH!sM3E}O2SFK!#FB$FGO!#FBGF0QFFQFK!#F7_F1Q1z!uz$;!s\$zO!#E[0L!#E['FJ!#E[~!#E[~!#E[7!%RX$!#E[OFB!#E[K!#E-H!'dA,!#E-JMQ!#E--:X!#E-/:!|s'N!#@>&!#D}&:L!#D}:Of0QF9p!0KT~!0KT8!#Dg;!#`s-D_!%[z$FP!#`k'D_!#Bs2!#Bh7PQFPO1Q!#E5$C!1K]$!#E5?Ci!#E56j!#E5=jO3SFQ!#E5+Q!#E55k!#E5$nQCv!$qe2!$qh'>{!#E81!$Q,,SFR!uS31Q1Pf0!uR+!&>r'kO2O1SFS!uZ-!vy$k!#bv&w!t;$x!vX/R!vX8<}O!'i#-!#FL$T!%WL~!%WLJ!+RN,!$rOD!+P}D!+O~D!%WnD!+O@D!+NyD!+NL~!+NL+D~QECO!+MM~!+MMSAXQAZQA[QA\Q!+K{1E!&2F&?=!{u/U!#I@2!s+M!#tF<!+Ku|!$oLUCSFV!wH$!#KU~!#KU+RQFT!#ila!$Fo$p!#KUCR!#KU6<}!#d0'E6QEFQ54Q!#d~,!#45&!#e'/!x~-W!#e04Q!#e'8!s95!#e5h!uoFW!#e5'FXO4SFY!#EU+=1!#EU1=1Q2f!um+1SFZO2!#E_&i!#E_-?\!#E_%[!#Dz+?\QFZO2SF\O2SF]!#84%!sG1!v[-^!#Eo$_Q;VQF[QF]!sR3!#D[-!s]&1SF`O2SFa!#F+%[O!#F+K\QFa!#F+b?\Q?\!#F+%?\O2QFZQF`Q!0zhM;^!xy8SFbOB!#Fl+_!%/0~!%/0N!%NI7!+h#+Fc!sE3:j!+gc,Fd!sE&!s/,c!$U`-O3O3SFe!$;`=:l!+O+1=:!+O#'SFf!#gGw!#[[&;!tl$g!#HxS!sg%Fg!-?x$F!#\6+SF!,e/D!$T/8<_Q!-}1F!-|2D!%MV[8I!%MV^9k!-|2d!vu%;3!-y?$FjQ!/?_/Fk!t'a!#9<$!%Qd'Fl!w2DY!#A$B!#NEH!+vK,SFm!#AU2SFn!$tX~!$tX`!#JN$nf0f4O2SFo!#Ou/F!-rh-FpO2!+Sl'8P!&9D$!#n[$gf1!+D3$O!$V[2!+DM$<O2Q!%Om$DS!$V^&27Q;CQ={O2Q;@Q;!8H3$7!+SW$!,G^$1nf9Q;DO2!#C4VSFq!#C=W!$vadp!/T|1C!#CU&!$V^'F!6$J+fAfNp+03Mp+03Vp+03Zp+03jp+043p+044!$vL&SF!2w6$!#Sb~!#SbBE8Q!%'h'=Q!%'J-!y=-s!#P,DE;O1Q!#Pv/!#SR3l!#SR6m!#SR=mO3SFt!#SR+t!#SR5n!#SR$qQCu!#R1%!#S3$>x!#DL$!-Gh%!#SN+!#D\&MO2SFu!uB8>x!#RI5v!#RI~!#RI~!#RI~!#RI~!#RIs!#9`E!-WN+Fw!sVAAD!#t<3!#SH~!#SHk!|+%FUO2SFxQ27!+x:~!+x:BQ!#R2~!#R23uQFv!#OAf8_!#OACu!#R26>x!#K%'!#Jd~!#JdM!%RHO!%QID!%Q&f!%PcD!%PD~!%PD7Fw!~9~!~93B!#CyTE0Q!%OL$E2Q!%O8-Fx!~0~!~0:!s+$!#B0%Q!%Mn~!%Mn-!%81~!%81~!%81~!%81j!#OD$?@!#S;%y!#~71SFz!{{f!%8<oEE!#F8+!$ed<!{ZO!%89~!%89HQ!#aS->{!#aS1>{Q!#aF;F^!#aF%{!#`Q+F^!#aF%|O2SF!+Vj%!sG2!va+!#aC$~Q;VQF{QF}!sO3F`O2SG0!#a-%{O!#a-K|QG0!#a-bF^QF^!#a-%F^!#a-'!#`C0~!#`C~!#`CQ!#_;,!#^dxFh!#^VZh!%Mu-O7SG!$TA+!#X;~!#X;gFp!#X20p!z~1Q!#V7~Q!#Ts~!#TsI2!$%W,F!,-7+E:!#RE$G!$%O/!#RR8Fs!#~{+M!v]-!$%T?o!#U$6p!#U$=pO3SG3!#U$'G3!#U$5q!#U$$t!'\+%!uO+?UO2QDx!#Tx+!3`@%G4!uG8?U!#Ts4G5!#Ts~!#Ts~!#Ts~!#Ts~!#TssATQE!#St~!#StpA_Q27Q?>!#Si~!#Si~!#SiPG4QG5!#~ua_Q8FQ;2!#SiBG4!#Si6?U!#Si~!#SiS!#wI2?!,`'=F!sB/!#w1+!#w&7!&rg+9U!''t;6!+IY$3Q<6O!0LRs8I!'%]$!sE:>TQ!358I!~C:N!'s+GER!t-Z8I!&F3^:}!/tHH!#5DNAT!#4~q!#BAf!&#I'6!#<c$AW!,G4$Q!#ro-4!&Ch%9O2Q!+I0$<G!/o=&=Hf?O2Q:0Q=zQ2!%Km/8!%Km'!#5eu!#rJg!$6oS1!,[a~!,[a4!#XE~!#XE~!#XE~!#XEpAD!#XE$G6!#XE2G7!#XE~!#XEV!%i^%MO2!#XM~!#XM~!#XMI?Y!#XM1?Y!#XM<?]!#XM$G8!$9x,]!#XM$G9O2SG!/[C%!sG2!#XM0G;Q;VQG8QG:!sO3!#XM$<!#XM$G8O!#XMJG9QG<!$:Uc]Q?]!$:U&]!#XM8G;!#XM~!#XM~!#XMV!$7J'8_O3SG=!#X[YG=!#X[2!+@K+!$1p~!$1piQF!/M\$SG?!#Xf/G?!#Xf~!#Xf~!#XfeG2O2QE!#@#%!#V29G2!#XS'2!#@,%!#XN?r!#XN6s!#XN=sO3SG@!#XN+@!#XN5te!,&?5!s$3g03<1!t2/!+$C$!t5$O2SGAQCPQ3_QGAQCR!s/'T!s/'V!s/'X!s/'Z!s/'\!s/'^!s/'`!s/'b!s/'d!s/'f!s/'j!s/'m!s/'p!s/'sQ3`QGAO!,3CCSGBO4SGCeQGCQ5lQ5SQ5SQBPQ2hO2SGDQ59O2SGEQGEQ5SQ!s7$p-0f0!sM+p-0f1g03=:SGF!4ZC%5VQ1=Q59Q!,G&'!'~x$8!'~xd45!'~x?!sE%!'~xCf1!09#%1f!2H|%}1si2~1kn200112l00012112}12~i301a!s?%30!s?'l12npB0130SG!uh$!v:$Q5V!v5%!+#n$O4!#^L+SGH!we$E!sS7FQ3RO4Q4FO4SGI!sN=P!s{4J!sS=W!sS4K!sS=[Q4c!tP+L!sN=NQ1y!sN+M!sN?3>!sN+N!sN&!sW?j!t|4O!sS=iQ1k!sS1P!t13!tCHr!tC4Q!tC@!#7p%!sX0R!tHXy!tH4S!tH@M!sS1T!sS<71!t$4U!x=@r!wm+VQ3`QGEO1SGWO3SGXO3SGYO3SGZO3SG[O3SG\O3SG]O3SG^O3SG_O3SG`O3SGaO3SGbO3SGcO3SGdO3SGeO3SGfO3SGgO3SGhO3SGiO3SGjO3SGkO3SGlg03>?SGm!#3B%1nQ7!%]-$Q1nQ1QQ7}Q7d!#H0/3!#\`+FZp,4FRzd!#t?&ZO2SGnQFXQ8z!%VK,3!3z8-23Q1!tJ$oO1SGp!s<&!sS+!%n>%3!tE%8~!sm1SGq!%nG0!t317s!#;D,q!#GY$Gq!&Ci/Q93!s[22?!tb&2SGr!sf$!s7$!sf%7QGq!%mr3!sf1Go!u:&7d!%mM1!sN:G!8x[+!sT+7d!s@&2hQ8z!+'r'!v>+3S!v8,3T!v8%!9Xq&Gs!v21!sc'!v+0!1b#%Gs!v+4!t:+!us/!#pa%Gs!us4!sU+!uE'3T!um2!sH4GsQ!'o~$!sH$3T!s:&!ua%!4M@%!ua,7{!xs-}!ua%!4Me&Gt!ua1!sc'!ua0t!ua&t!ua4!t:+!ua/t!ua&t!ua4!sU+!xP+}!ua2!sH4GtQ7{!xD,}!s:&!%qn+!#K<-!#KT-!#KH,!#K03Q!#Fz7!#d~4Ec!#eB:?!+d-5!%rS1=5O3SGu!-bB2!#eq-SGv!$]x=!s+&Uf7!&ss,Gwf7Q?7!-|@;7!,0^$!sY0x!+2>7!s6%=s!sR1yO!/IY~Q!+19'SGz!#q^B!0^OB!&6[%pO2SG{!t'2|!#YZ$!$=?C!#e,:!/J9UD7!/J92G~!#[qH!,46%Z!uK-9O2SH0Q8RO3!0&^'!%jM%a!t;'qO3SH1QG{O3SH!+R^,!uiY!wVE!$L'E!u4&eO2SH!$^p'H!$^+AH3!x'0!x$$H5!u=[~!#`,NH0!3uS$!v|6eO3SH6QH3O3SH7!v|~!v|M@!%OF'H8!&q]$8SH9!vG~!vA&!v<58HO3Q@!vA$:!v96!uXV9|Q!%rp+e!3wW$H;!#YmG!x9&;!|7%!sl,|!s/'!0gC$q!u+%;pO3!#Z6-H<!#~C}!#9d=7s!0`i%?f7!#<F/SH=QGo!/J$+H>!#CY&QQAB!#Dg,!#=k&f4O2SH!2Bi$H@!#;r+s!#pN$Q!/CP$!t00AQ!s|+:>!so,5O2SHBf9O2SHC!so3Sf=!#=b'!sd'f9!sc,6O2SHD!/K[-!#?%%:?Q?!/+-+??!u91:?Q1nQ>\!#\F0!#hC0SHE!s5/!s+2!$$nU!&$}$H!#A:$HFQ>^f:fAf!5]^+f;fBfIf?f@fFfGfMfNO!#\h$!#\z$ti31!/EU%5pB2131i32!s7&!yN$32i33!s7&!yY$33i34!s7&8!s7$4i35!s7&!s{$35i36!s7%!&%I$36i37!s7&1!s7$!zK%Mi382r!s8%8i392q!s2%9i3:3H!/GG$3:i3;3H!3w|$3;i3<3H!3xB$3<i3=3H!3x`$3=i3>2H!tN%!#_G$!&'>qO:Q!#Y?C3!#Y?e0!#Y?@0!+Y9HHG!4K`8O2SHHeQ!s&/5lQGEQGGQGIQGkQ!#OX+!#Kj'a!%o[%;Np,3FR!%Eb&;NO2SHIQEt!%Y<~!%Y<F!$$h9!#BUA!%oY$!4SlR8lQ27QF6!4SX/Q!4SK~!4SK1!zD>HGQ6FO!2iv$!,tc%O2SHJeQ!s&/!x_,JQGj!x_-nQ81!yH$SH!&Zw$QQ89Q81!#U<-SHLQ3F!#U?2sdQ!#U4&!'8H$3O2SHM!#Ny'!s;$!#Nz'!sx$8~!sP-N!-W?,HOQ91!sB-P!#O&/HN!#O&$HN!#8X1QQ93!s\-R!#O1/!s\%7QHN!#O1/SHSQ95!s\-T!#Nn+81!#O8,SHUQ96!sO-V!sO,HNp,1!#Q{'SHWQ81!s>%Q!#Ta%!+::%!#Ta+?!#Ta,E!#Ta%!:0h%HX!#Ta1!sc&!uz0X!uz&X!uz0Q!4Rf$2!#Q~2!sU%7QHX!#Ta4?!#Q\13E!#Ta2!sH3HX!4RQ-3E!s:&!ua%!4xN&HY!ud,87!xh-9!ud%!sN+Z!xg/[Q91!sA,\!uj1Z!uj&Z!xf2]Q93!s[,^!up1Z!up&Z!xe2_Q95!s[,`!xd-9!xd0aQ96!sN,b!u|-ZQ87!sN,cQ89!s=&!#U#v!#Sd?!#S7+!#ST%!#S,/Gwf3Q!#Rk$SHd!#RnB!#Pv[!#P0]XO2SH!22#$!#P0'!#Ol,SHf!tbC!#Mz~!#Mz-!20L$!tn$!#M^L!#LF~!#LF$e!t`$!#L,5!#J0$SHg!#J3~!#J38H=Q!#Ie-!/5w$I!#gU/!#IX+SHhQ!#I@-!4@C$>O2Q!#I3,!#G`u!#GV,p,1S!#GQ6SHi!vA$!#GT%pB213!#ET$!#Eg$!#Ez$4!s+$!#Gg$!#G\$!#F_%!s2$!#GL$!#Eq$:!s+$;!s+$<!s+$=p!#F1~!#F1=HG!4+o8O2SHjeQ!s&/!#>p+KQGi!#>p+HKQHLQ25!#>M;HMQHOQHPQHQQHRQHSQHTQHUQHVQ!#;n4!5<V%!#90+!4,D'23Q24!#lc%!5<{%Hk!#l]1z!#;n5k!#9&%k!#;n3!t:+!#8|-!3Q'%Hk!#lF4z!#;L124!#l@2!sH3Hk!4,9-24!s:&2hQHYQH[QH\QH]QH^QH_QH`QHaQHbQ!#9?~!#9?1!#8[f!#7A~!#7AR!4-P&!#7A6!#5X~!#5X>!#5,51y!#5,~2NQ!#4_~!#4_~!#4_HW!#4_9leQ!s&/!#4_+LQGh!#4_+!3\R$Q!3XR$!#R,%fQ!#Qz~!#Qz/!%pKW=!/?t`BsQ8!+:u,!|\G;:Q5K!#b`-Bs!'tV-!%osJ!{r'7Q:<!$<&$!#7?$Q!&5a%HmQ!+3~$4cO2SHn!#_@'H!19]$!s1$m!sQ%o!#_0/!{~+f0!+9H+!$P?$!+4G~!+4G-!zhD!3JS1O2SHpeQ!s&/!zc,MQGg!zc+!#Pt$I!&+5%!zc&sQ!#Y_~!#Y_a!46rB!&$2$!-[fR:YQ27QFN!-[R~!-[RD!xTBNO2SHq!3$+-O2SHreQ!s&-SHs!xZ-NQGf!xZ4!3#`$!xZ~!xZmO!#3HF:N!#3H'!xeTQ!~d&:P!~d%!xm~!xm]Hq!2mf-O2SHteQ!s&-SHu!~>1eQ!xt0OQGd!#_`/7!&]y$SHv!#_`&5Q7g!#_`0!&|2$0Q=!/Tp,!#HI2p!#_p+!&xG,3O2SHx!#H$+!s@+!$/v+g!#H-$!sZ2y!#Z>-zQ91!sG3{!#H@0y!#H@%y!#ZD1|Q93!sa3}!#HL0y!#HL%y!#ZJ1~Q95!sa2I0!$0H,g!#ZP-I1Q96!sT3!#Hd-y!sC+!sZ,3Q7g!sC'!'$M$v!#KP1EW!#KP,0QEW!uU&Q8~!s3,!#KU-!s;&!v;08~QEA!ta&4!vF%I4!vF0Q93!sI'!v:08~QE\!s`&!+dN%I5!#Kk3!sI&!#Kk,0QE^!s:%!'#\1^!sP28~QE!+:Z%Ea!#K{+0!s<+!sJ&L!s4,z!5[D'I6!#`{,3!#`{,5!#`{%!sN'7!yc-I8Q91!sA,9!vH0I7!v=&!#yG1I:Q93!s[,;!vC0!s[%7QI7!yW1I<Q95!s[,=!ul-5!yQ0>Q96!sN,?!sN,I7Q83!sN,@Q85!s=&!#Nbv!#DV%!$6f1!$6]4!/vZ&Gu!s8'G!/>&4!sn4!2rr4!$7h&!//T':g!sn7!$7S,IA!#bmE9QA:!$7C,A9!//K-!$vh-U!$7%'A;f9!+>S%O4SIB!$6|Y!$,yD:rQ!$5o%IC!#cw~!#cw8\O2SID!$,Z%<B!24Q$IEO3SIF!$jC$IG!#d32IH!#Sp~!#SpMID!%rS$II!#d6Q!ws\H8!'F_$8!uV~!uP&!#dv0SIJ!tAC!#Fu@jQ8FQI!1~k'!srB!%p^,!#f7%IK!s,%L!#Wdq!'G06!#4?C!$1]$:Q2?f9!#7<1M!#fj27!1II%!$/E-H?!0TU/IN!#8@%!07,&!sy1O!#Y,/9f7O2SI!#BX$Bf;O2SIQ!#:E'!sn%;@f?!#;T'!$1M';!sY$Df<!#=5,!'GS$!#9c$=VQA!2FU'QA@!u&1=V!s<$=!$1I>!s+/SIR!sA;!#ZlQ!'Gr5!#i#0!#@r,!'G?1O!$1k6p+04?!$|m$CSIS!yM$!#[i~!#[i~!#[iAj!#[i8ITeQ!s&/!#HZ+PQGc!&CB%=1Q2h!t/8f0!sv1!|E$!$/T,!wU,<Q=1!#Hd/3FRp!#Hc%!#\R~!#\R+!#O?5!/um~!/um+!2>ZB!'hs$!/u2n>!$z9$!1C}Hf0!'p\6!'3Y+!'p1'O5SI!'-u~!'-u-:Q!1=z%kO2Q>cQ=1O1O6!{KCiO2SI!'Nn%!{N2WeQ!s&/!#Q</bQ!#W22aQ!#Q`2`!sJ1QQG_!#rP,vQ!#Q='>!$WI%!#Q=?HxQHzQH{QH|QH}QH~QI0QI1QI2Q!#N64!'|j&!#r`+nQEW!#Ra,IX!#NF/I!$/#&Q8~!s3,!#NF-!s;&!#NF3!'}4$SI!'OR%IY!#9v/Q93!sI'!#NF21nQE!&<Q-I!$,f$SI!'OW%I!'OW4!sI&!#NV/1nQE!%Zx,SI!#Nz%!#Nf0I!#O82!tO&a!s`/]!sJ%I]!#Nv-!s<'!sZ,L!#:y,!sA'I6QI8QI9QI:QI;QI<QI=QI>QI?Q!#LT~!#LT+!#Jh,!#IeD!#HzD!#GL~!#GLPI!$-I+!#GI5!#CX~!#CXLIMQINQ!#BI0QIP!y>-!#BC,!#@h~Q!#?w~!#?w~!#?wHr!#?w9^eQ!s&/!#6q+RQG^!#?@8>{!#?@~!#?@~!#?@a!1\YB!%ot$!#?@n?C!#J3%?!$Vi,SI_!05GH!#>}~!#>}1!z<;IV!#K},!z92`eQ!s&/!#>>/]!#>b3\!#>b3[!sJ1SQGZ!#>b8?Z!#>br?x!#>b1EY!#>R/EY!#>R,!s3+!#er/Y!#>R8[!#=`%a!#>R%a!#>R4[!#>R78~!'e^&SIb!sk&!/zj%Ic!#>M4b!#>M4E`!#>=6!s<'!#e}/!sd&Eb!#e}/b!#>,-8~Q!+%j'!#>$S!1\?:E!{f%d!%:l$Ie!t-%!1[~@F!sZ%f!sZ&g!wo'AQ20QI!1Zd&Q8~!s3,!#CC/!s;%!'l:GG!t9%!63@%Ii!wU&!6HQ%Ij!%a+/Q93Q!sI&Q!1[gFH!#Ug$!t$$!6Ch%Il!xO&l!xO5!sI%!'lODI!s}-m!sZ%!#D-1m!sp2!to;J!sp-n!sZ%In!#D>/!s<&!sj>K!sj+!sQ+!#C|ZQ!#?\=!#9<%_Q!1J^5>!1LZ-!0yD5!21`,!1Oa&O3!0^-&g03?Jg03@6Q2hQ6\g03@W!sT$<Q!//X%Q13!s4&1L!1IPM11Q!1U=&!s$>2O4O!0xe-A!s+$!1Z<'z!v}$9O!uV+9G!1Z6%!#k#$!0c{4>N!v6,:j!#kS&!t-+P!t70?~!'p'%!sj5!vl19MQ9NO3!#lN1O2!%B5$!w_3@:QA8!w$&!s7%!0bf'!ti+fO!24i$!sM/!ut2!1Me/!s/~!s/H@2!x:D!s$^SI!;>/$2SIp!wY/!v0%Ip!xq0!vb%!1S=,IoO1SIq!sf%r!1%$/!vp1!sJ's!1Uu4Is!1%L4Is!0kJ/!tF$Ir!1R_%!sH'!x3%!y20!0hf1!xE31!vz'!s+~!s+gS!w|C!s$mSIt!s/'u!wi%vQ@F!wU3v!wi6v!0p54Iv!0mV/!yE1!t-%!1Wk4Iv!1^e-!}:8!tr'!s$$2!xg4!xe4!-Kv$7O2!~d'=!z5$!~P0!sJ%5!sJ+!#7z+FO3!#4o%!sU-!#3N'O!#3C-!1Vb3Iv!|?0F!so'9!0qO/!s$,!%qgC!#zD0;Q@]!%2a;!0nE$f5Q@_O!,w1>@`!1US,!si3=9O4f;!#zu'!#zrY!+#%D!%,3H!+#%f!0o}PII!1TW@4SO2O3QH3!1Po,!#ZBZ!%10l6\O2SIw!$FsGIw!%1,3!#\S~2hQ!#~^$!$Qq%1QIw!vZ~!vZOG{!vO'!$&=$!u}~!{9&!u},6QG{!u}~!u}+H8!1^n%!t0C!#~|D!w/]ID!zXIFQ8!/<'/!t`+!$#A$!s$1!#bju!0vD0!#J7F!1U#%HQA!6m{'!17C/1n!&nu$!%pm%nQ@of9!#PE,!#U'$!1T`&!#To/!$$319!&oD$!$$30D!1Th-!#Ux-f=O2SIxQ2?f=!s}9f=!#R=&3f7!+HA$!so2IxfB!s]@8!s]2!sZ$!#\u$f=Q@zO2!/?v%!s:&<!+pk%9f=Q2!2n]$I!;u$$7Q@}!sH%1aO2SI!$AS%1nQIy!ui1!sN$Q1Qf=f;!v,/O!$$x?!s+P!#gEZ!0xL/!%3p$!+XI$f;fAfHf:fO!$%=<VO1fBfIfP!$%=-fTfUp!49'%4F!#V6$!#_N$!%3@%p!#h+,i3?!%3;%!#hU$?i3@!s7&!#h`$@i3A!s7&!#hk$Ai3B!s7&!sp%Bi3C!s7&!s{%!#`{$Mi3D2r!s|%Di3E2q!s2%Ei3F3H!%5,%Fi3G3H!%5K%Gi3H3H!%5i%Hi3I3H!%6/%Ii3J3H!1Tk$3J!s+$!#j&~!#j&ay!#j&9zeQ!s&/!#b9+TQGY!#j&8?Y!#j&~!#j&~!#j&a!0xPB!&%Y$!#j&nA!4^%%QAF!#j&-{!#j&~!#j&sM!z45|eQ!s&/!z4,UQGX!$tU23K!$tUi!+>Y%!$$s+!0dl&23Q3J!$tU%!<:;%I}!$tU1s!#i24I}!#ck%}!#i#3!t:+!$LV-}!#c@%}!$tU4s!#h?13J!$tU2!sH3I}!0dI,Q3J!s:&!$tU~!$tU~!$tU~!$tUg!0SH&!$tU~!$tUfr!$tU~!$tU~!$tU~!$tUJ!0C^7O2SI~eQ!s&/!#4_+VQGW!$lp4s!$g<~!$g<n!0IXB!{e%Ax!$g<[A{!#:`&z!$g<~!$g<d!0=F,O2SJ0eQ!s&/B1!x_%!0<mPg03A8SJ1!#:m&G!%xF%GHQGlO3SJ2O3SJ3eQJ3Q5;Q5?!%x;$J4QJ2O2Q1IQJ4g03B>SJ5Q2}g03CEQCH!xV$SQBPQBP!zi%_QBP!7I-%!zr$1SJ6Q3`QBPO1!0=B$!#bi2!s%/!#p},!<TX2SJ!2=~,!sn71Q!sH@!#g;4!tD14Q!t>1!s$1!su&35!s~7!s%+!u>4@!syE!v&?!ts5P!sv=!sz%!%TF4Q3`g03DHO1O5SJ8!w`$!s%~!s%B77O1SJ9!u=A!s$WSJ:Q5!<R0$]!s/^`Q3]!%W~2SJ;Q3_Q1?!{+$Q8sQBP!6zu,J<!sD/!s4?!s`&F!#vc$!s<2d!s<8g!s<1!t:M!tH778!#j<$!s<&!&7k:SJ=g03EMSJ>Q31QBRQCIQ2gQ!%\Ea!{Z,!#O&'!%\E-!z}:O3O2QGBO5O7Q!#4T$?dQJ?g03FYp,2fxQ2}QJ8QJ:QJ;QJ=!t}&GBp+045!u#`2!u#A2!u#;SJ@Q5q!%^G$Q31!7mc$43Q33g03GdQ6GQ35O1SJAQ!#6-+z!#6<'J6!s/&6[!sF,4A!#6\-4B!s40C!s40D!s40E!s40F!s4,xQ6IQBM!yv%BPQ6O!s/&78!s8'G!+F}$JB!s7'F!sc-P!sc/5xQ71!s70yQ6!#8_/63!s4+BM!t8'0!sF-6!sT07!sT,N!s=-9!sK0:!s4+6V!s/'H!s/'!s]/>!s]0?!s40@!s40!w,$!#:M&!s$aSJCQ3_g03HmSJDg03J3SJE!/6E%3!xa&JB!0@G$JDQJE!7f+,xQ6!y?$22!$,-$!sJ-!/7j+!sk'!7cp%!#|y-8!#5p-FO1!t4?x!t/5k!t&3]O1SJG!snAq!sn2!7ky$F!0CV-`QJD!|=5HQJ9Q!/F?$!/Gr'!/Ga'!/GP'!/G?'!/G-'!/Fu'CGQ!/F~13zQ?}!t\%!s=0!uL&!sB8|!s=84A!s=9B!s=9C!s=9D!s=9E!s=9F!s=85!uJ95{!s=9!uE95}!s=9~!s=860!s=9!v`962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9!zB&!/O%2!s$c!t6$NQCO!s/&6S!s/'R!s/'X!s/'^!s/'a!s/'k!s/'o!s/'s!s/'z!s/&72!t$3Ci!s/'l!s/'!se'CrQ3`QCN!#3#-SJI!u1=!&S%$CNO2SJJQ!/F&$!tC%6S!vc%!s=3a!s=9o!s=5!7pf$!s=8!sT:!t&6!7s?$!s=8o!s=9!sk7a!sT9k!t&9k!sk<!sT7^!s=9X!s=9R!s=&`QJJ!#;gDQJ!1]$$SQGEQBPO2SJKQ5V!s4%QGVQ78!t2&!s=/U!0UV0!sB0S!sB>Q!sB>O!sB>NQ6g!s=6MQ6d!s=6L!0W['!s=0K!t/>J!sB>H!#;c1K!vt<9SJLQB4!#V4&;Q5Sg03K9SJMQ5?!0fN$2SJNQ5VQ!s9,Q!s[$O4SJO!#Tu%Ng03LB!#G[+5N!#G^%!#Ic4J@!#HI%SJPQ3!0gZ%8QJOO3dQ5Og03MCSJQQ16!1kq$6f1O1Q!0\{%6f2O!5zT$!0n/&5Zf3!8T0$Z!<x@$O3SJ!$aJ%!sI,!66/$!s/$0O2!sc%16f3O1f!7p`%1000SJSQJR!sB&4O1!t$$!sB&g03Ma!8Qn%3f0n20!&_z&12!s-%0i3K2b2pB013Ki3L2b1!s2$LpB012nSJTQ!uM4JSpB113K!s+$LpB1!sO$Uf0Q1<Q3!<|w$1O1SJV!+eF&1!w8%!uM$!sK%!uO$Q1<QJVO2O3d!6pm%cf6f5f4f3f2Q;KQJ4QJ2!s+$!#ZM&!&'a$6!&'ae3!s6,!#LA6!sE$!&'aDJWf0O3i3M1l!vV$Mf1QJ5!yj7PO7f0O6ON!8<-,=g03NESJXQJWg03OJQJLO1SJY!yB$2=Q3\Q!&fM$!=$@$3PNg03QVQBRg03R^O2QJY!$=?$bO3SJZQ!0jS&!9\-%J[!0j_$48!y|%!#h4,0!tM%SaSJ\!&eF%4QJWQJLO4!8=d946!#O#%4!8=d$!s@&f0Q!0eA$!u;$Te!u;&]O2O1g03UgSJ^QJW!s_$g03Vn!sG&_O!9Y/$O4!$&=&!8;r$!v?/QJX!xb&7!xbf4!xbA4!xbJ`Q!wh0!w=+!w4+9!w48Q!w/+5QJ`!w/@7!w/&5!w/:`Q!v}%QJ^QJ`!sy&!vn9!8C5N4!9P,%4!9P,$SJa!8C8VU!z/%!8C8%4!9P0'!9f`AUf0O8SJb!tm$!8C]04!9PU?4!9PUb4;!|;%c!wy1O!$G:7!vt$!8C`0!zh29!zhf6!zhA6!zhJd!zh=!ud3!z_07QJd!z_5Ja!zH5d!zH/d!sb&!zH3!v=0:!v=f7!v=A7!v=JeQJYf1!v=5!y/+<!~#B8QJe!~#@:!|_&8!~#11!v]'e!v]/e!sy&!v]1!}wP!9Mk%4!9Mk$SJf!}w\!9Mn'4!9Mn'!}R9!9Mn?4!9Mnb4?!}R%g!}RZ!z5+<!z5f9!z5A9!z5HQJYf3!z251Jf6f1O2Q!ua3!z/0;!uD&=!uDf:!uDA:!|SJh!#3/5f!{P+4!{P'h!{P/h!uB%!{P4!v147!v1$!xx%@!}CB<!v:&>!v:f;!v:A;!v:Ji!~{@>!}c&<!~{15!vQ'i!vQ/i!sP%!vQ0!~yP!9M2%4!9M2$SJj!~y\!9M5'4>!~yA!9M5?!sc$!~y`!9M5^!y~29!y~-B!y~B?!y~&A!y~f>!y~A>!y~Jk!}:6j!yg+!11B&Jk!yg/k!uB%!yg2!u^-@!u^&B!u^f?!u^A?!u^Jl!|^@B!{H&@!|^19!uu'l!uu/l!sP%!uu-!|\P!9Jp%4!9Jp$SJm!|\\!9Js'4B!|\A!9Js?4!9Jsb4!9Js^!yJ+B!yJ&D!yJfA!yJAA!yJH!|#6m!y0+!19W&!u&%E!u&fB!u&AB!{NJn!zh/n!y~%!zh0!zS9F!zS&D!zS&o!u`+=Q1P!#|Y%pg03X1SJqQ!s%4!sb&Zg03Y3SJrQ4FQ1kO2SJsO3Q1{Q!s9&n!ud&C!+aT-!#]9$PQ!%%F7C!#_z$!&|k%1QJr!#xF+GO2SJu!t/=M!t&0Jt!tA-!so1FO2SJv!so<22!so4M!sj34IO2SJw!w0+SJx!'K,+!y[/!vy2!y[+F!y[fC!y[AC!y[JyQJA!y[+y!xJ%JH!y[D!<Wk%4!<Wk$SJz!u`+>QJpQ!yN;EQ3ZQ!y>:D!y>3SJ{!yA<D!yA%|!z8&}O1Q!y4:D!y4+SJ~!xF,|!y7/SK0Q!y&:D!y&+SK1!se0!y,$SK2Q!xx-!#5n$ef0O1QJxg03Z0SK3Q2hQJ!+yZ$!vl9!;9o%4F!#:20?!vi?F!vi>E!}%6!tb%u!sV=!|P1Id!|P1v!s_<!|@/IeO1!v-1012kf0QJ|Q>cQJ!<h^%!|2/!yPB!xq$J|!u2/~O3Q!ww-!w]$!wM1QJTQ!#h:'6QJp!#h2&5!#h226!#h2+p!#h2/!#C|&K!sM$5!=~`&<!sj$dO3QJpO3Q;KQ1=QJpQ1!#>B;J!xJ&H!|8%K4!uf+Af0!xL<H!xL>G!#6O6Ih!xM=G!xM6h!xMGG!xM3i!xM&SK!#bS$O4i3N1bpB013Nf1Q36f0!xO2!v%-!9Y{%4G!{M1@!wj$!v#:G!v#>F!v#8f!v#=F!v#6f!v#GF!v#3g!{N1g03ZLSK6!#DIL!;:_%4!;:_\Up+04!;:_'4I!#DF@!;:_?4!;:_b4!;:_YfAQK6!vJD!<c7%4I!yN1BQ!=y2'!v[Y!<cH'4H!v[A!<cH41JfBQ3;O2!vb,!<cO,!sJ/=O2Q3@!s>5!=w:&!s>3DO2Q3G!s>5IO2Q3L!s>5NO2Q3V!s>5YO2Q3ZO3!wv01JfD!#Q{,!<diQQK5QB!~<1!#4}-Q36Q!~v+!wVWI!se$!#4$&!#l~HQK5!<7x$!wz,QK5p!}j$!v2%!;eQ8QK5!=}d0QK5!%B/%!vg/A!xS2G!xS6A!xS:A!xS:A!xS:A!xS:A!xS:A!xS=C!xS-L!xSIf0!5'hcz!#GH'!7U;'!s7&!$jM$!,;L/K7!7UEA!sr'!$B\&!,+Kd!3eA%!,+KCK7!+/E&O4!5-'1!5'W&!tc'1gO2SK8!5-'K!5'fj!5,x$!5'fDK8!uA,O@Q:aQ:cQ;rO2!x[f!51@+z!51;+k!5/W$K9!xLB!5-p&!xBi!50nDK9!xB->G!v&+>IO2Q:`Q:eQ>HQ>JQ;qQ;s!v<c4C!6w3+!s2$!v<%3f!1b{$K:!51}A!6vgj>!7^%IK:!v<-:_!v<%>IQ:d!0[i$!#7pRO!#CV;N!#CV&SK;!#BG5M!#CY-SK<O2SK=O3SK!1rq$!#On3!3y=$K?!#Cz%SK@!s{;MO2SKAO2SKBO3SKC!sv&K!'=&,SKD!#D1%SKE!sn:22O2SKFO2SKGO3SKH!sn-!t1$I!#GI'J!#:j%MO1O<SKK!#:mHJO8SKL!#:p2!#7p$!#:pAJ!#:p2J!#:p$SKM!#9//GQ3;O2SKN!#:v+MO1O1SKOO3SKP!sS3=O2SKQQ3@O3SKR!sD3BO2SKS!1wy$KT!sD3DO2SKUQ3!vK$V!sD3IO2SKWQ3LO3SKX!sD3NO2SKYQ3VO3SKZ!sD3YO2SK[Q3ZO3SK\!#;H2I!#;H,!;OO5SK]O2SK^O2SK_O2SK`O2SKaO2SKbO2SKcO2SKdO2SKeO2g03ZfSKf!~qWp,2HA!{y%KEg03\>SKgQKgg03]W!w@$g03_0!<[L$4MO1g03`KSKhO2SKiO2SKj!#^;$Kk!#]R$KlQKFQ1zQKI!77g%!tge@QKkQKA!s|$DQJFQJF!s|f;QKjQK<!s|$?QJGQJGg03ac!s~ap+04N!vJ$QKhQ3Sp+04KQF2!$ui/!#63B!%K3]!#9`'@b!#6O=!%+Y'1kO2Q8<!889+i3O!8?O$!'E\$Oi3P!s6%!$|;$P!sa,Kh!#9+$Kh!%j%%eO!0X['!%'4DQ2!$xe?!ua@:VQ9]!,rQ+!$x>D!#YJ$:XQ:X!|v$!$x13i3Q!u\%!$~_$Qi3R!s6%!$~i$Ri3S!s6%!$~s$!&#D$!2I;4M!t8&1zQ1zO3eSKm!,cm&nQ28QKjO1SK!/%X,SKoO2!sI-!#94&KnO2O2!7$B-!#8+$!/ML'?f0Q2<!#Lj'kSKp!&s6~!&s6_!x:@!6qg$>0!x:&SKq!%/_CI!%:nB!7>vH!tB+!%:nL!uy&!%GR$!9FQ%Kr!5]d$KsQ8!|+$<g!,d0$AUO!%:i=!&>95^!&>0$Np+04OO4SK!+<0~!+<0-Kng03c;!#4d%iO2SKuO6!7F'%4IO2SKv!7F'+!s7%wQ!9/N-!s:%x!ue1SKy!7F9/4I!7F93Kz!7F9/KxO2SK!:T5+!sI$|QEKQJG!sC$!sN&JGO2QK!%'H$kQ8~!sE'SK!9?&1!2I,'K}!%'T-3O!s+$Pi3T!~5%!%2B$T!}u&K}QK}O3eOIQKm!};&Ko!#3O+!#BP'N!#C@'~!y$%!~7,L!2Ka+!}|6!t6&~Q1nQL!s]01O!2L@~!2L@-!#7#]!&\+%H!%_o1!s=+;pO3SL2!s-&3!#7NQ!vh%MO2Q!v+%!#7U$!|3,O1SL!8Dx~!8Dx+MQKnQ!{r$28QKkO1SL5g03d^SL6Q!#A0&L7O6!y;9!#J-4N!xS%8!x`/9!sN/f0O2SL:!yRE!s]1QL!s^$;!yS~!yS4!#8Z@!yV@?@!yK-H!%fE&!4t>$SL<O!yHI!#7:/!w;-!1y@$SL!&Xt,!yj&nf!#N}-L!%Xh&!#7;/!y|'!vz+O2SL!'b@-!z,~!z,+L5Q!ym1Kp!#>K9!#5Y$L!9#4%L!#>T1L@!#>T~!#>T_!#>#f!#G7EL2!%c_GL2!#>Q`!#><'!#G}%nf!&{o-LA!we&A!#>TAQ!#>2~!#>21!z$1EKQJF!#<R/F!#<R2!sE%SLB!#<R1KvQKyQKzQK|!#<^'LB!#<^6p!#<T-LBQLB!#<T11nQL5!vW/CQ!#<d822O2SLDQ!#<U3!#7%-LDQ!#<>,!#6I<D!tF$!~y0E!#<u~!#<uj<E!#6E+L3!+QL-!#<YJKrQ!ua%112<Q!#<D~!#<D7!z;'28QKlO1SLFQL6Q!#VI&LG!#5X'!xv2L8!#BU$LHQ!#;r3!xo0HQ!#;Z,!xo=H!#<:0!#Z,%!#<7~!#<7iAD!#<75L<!'|90!#<4VL=!%ov&f0!s6$>!$#n,!#;|1Q!#;e~!#;e?LFQ!y;1!#;m'KoQL@!#;y@!#rT%L1!#;y/!#;v~!#;v~!#;vk3!#;vH3!#;vqQL!/bK-LI!wc&I!#;w~!#;w_!z:'EKQ4I!#<#$Kw!#;w/!s=&SLJ!#;wFJ!#;wDJQLJ!#;w%KeQB6QKLQKeg03fASLK!#c>[QKHQKIQJwQ!sk`EQ1zQKG!skaCQKDQJv!ska@!tX$B!ska>QK?QJu!ska;!tX$=!sk_p!#tD$SQJsp+04J!#e9MDEQ!1;~6hO!'Pb,3Q!s+$Rp!#c^@D4eSLLQ;KQ59Q4FQ5!5L[%Q3S!7|N'SL!&U:$!~G$n!tvNEnQEpf!1E'3!tvW27QEv!tT$eQ2gQ1@QJsO2SLNg03gYSL!<lI$kO2SLPO6SLQ!#8b+3S!3Vc$?!#;8$!uO$QLN!#;8%2QK3Q59QLN!ur$!sX'2O2SLR!#a#$LM!#9='nf0Q4FQLP!/tM'3Sf!#9g$f1Q!-nF$g03hiSLS!sG'hf2!sG%2Q;GO!t#$!5Om$=!??+$S!sF,2J!sF%U!sF+!:WF'!sK-P!sK%V!sK-R!sK4S!sK%W!sK-U!sK4X!sK%X!sK-Z!sK4\!sK%Y!sK,!x;'!sK-!:[V$LZ!sp-!;`J'!sL,m!w7$:!sQ$[O2SL\O2SL]O2SL^O2SL_O2SL`O2SLaQLSQLUQL`!s/$VQL_!s/$WQL^!s/$XQL]!s/$YQL\g03iCSLbQLZQL[!+xX%!x,'EvO2SLcO2!s;0!-r<$LdQ;VQLRQLc!sA,!-qx%LRO!+x#@f2!:b&$!7u}%Le!-qu%!-p>,LdQF5QF8f0f!;T]+!#d\$!#:{'|!$RG0!s:$:g03i]SLfQ3_Q5TQ!:`Z'!8>z%4!s>2p!%l7$!s>4!;Ai1!sC3R!sC?!;%w/!sC3!#^='<!sC5!$UN'2a!s`6!:^>-!76f$T!$UB2O!?1`$LgeQLfQ5U!s4%h!+ux$:i3U2x!wO$3UOB!#4=MF@QFAf!0fa,4<!#48U7`eSLi!#6051z!#60,j!#60,SLk!ttOCQFEf!16A,!ttX27QFF!#6-$SLl!#61%K=O2SLmQ!#6+$K<O2SLnO6SLoQ!#6+'1z!#c1$p!#6/'!uN$!#6s&!$,p0N!$L812!#6S1!s[8O!$0:/Lq!sV$!#6z'1z!|[%r!#6z%j!#6z+SLs!#6}%!u6$!s`$!,OQ'z!#7,+!-^m$SLt!~~$TQLaQLb!#3S%!~y&!t+&FFO2SLu!~y&!s;'!-^c$Lv!~y$rQLu!sA,!-^W%Lr!~yGLe!-^U%!-]R,LvQFMQFOf0f4p,1S!~j7SL!%y1$:Q!{h$!{^'!{XU!%|z+!'Ms'<V!'M<1SLx!#KsM!#w?<8]O7SLy!&3{MD!3IEP!&C\-=Q8N!y=%z!6/p&kQ><O!&3#@=f!2=N$!zD$UO!'6N/3lp+04FO5SL{!|{W1kQK?!|{$|!~y&!$BY'!~~'L8!~~-}!#B0W!&&;/!x#-!&Ua$Dq!80v/L~!x<Z!/U:B!7\U$!2^h-M!/j2+ED!&,'S!&H~1!6[:%<e!2^Q&M!9:-&!:F=$QAUO2SM2Q!'<>$2A!xeBS!xk,[!#}23!xu8EO6SM!#6rW!$<@$FZO2SM4!#F,0uO2SM5QLO!$m30M6O6SM7!#7#+L8!#F,/!yL$QM5!#6X1M5!#61,!#t=3P!y{$M8!|2$M9!#4k$1nQM!zA,O!#FQ-!t`'M6!#6O+!s{4O!s{%:!#6g+1nQM:!,<6'!#6l,!#CAFb!#CA$!#78%!ts1!v_%;O2SM!0g&%!sF1!#95+M=!y9%>Q;VQM9QM<!sq3`O2SM?!#7^$M9!#7^IM;QM?!,<XbM8QM8!$1{%M8!,<X8M>!$5qP!s%+!#7x$!6{@'!+oj-!2x/5O3SM@!#351;t!']q0!'^2,SMA!#3BB!-L,D!-HTD!'VG,!-Fl$SMB!&9IT!wg1!z{&f0f3O2SMC!zl1C!yQ/!&R?'<NQAUO2!7{&%27!5xk$Q2?f4Q!5xF$O!|?'!#3n+SME!#3w?T!#yk'YO!&PC,f!;_z+f!sD$Ip+04JO7SMF!#3xR!s+$|!#J[4!#>v9!#F4-LkQ!#DE+BO2SMG!#DE&AO2SMHO6SMI!vp&!#D;?K~O!#D#NMO2SMJ!#36$!#CU/!s;$6QLtQ!#A5t!#@rO!#@SO!-1^$!#@SV!#@I-?B!#@IBQ!#?}\DO2eSMK!#?};9!#?}+ML!#?}o!#?hD!#>w,Fz!#>waM1Q!#>S$I_!#>SKQ!#=}\D!#:D%M!#=}0vO2SMN!#=}/FO2SMOO6SMP!#4Q+L9!#=}09Q2fQM!#]+2M!#]+,M=!#=e$Q!#:}+=!#=eAO!#=e-M!-Mt-MR!#5o0R!#=]i!tk0!v?%SO2SMT!#=]%!sF0!#PI/SMUQ;VQMQQMT!sn3`O2SMV!#=Z%Q!#=ZJSQMV!#=Zc=QM=!#=Z&=!#=Z9U!#=ZY!#=%,!#<_D!-&9,!#;liMD!xr1D!wW1Q!#;#BQ!#:P~!#:P@GO2SMW!#:P&!|o$XO6SM!;?y$!#:PALD!#:PN2!zZ$Z!#:P6Z!#:P~!#:Pz!,mK$!#:PbAF!#:P}IO2eSM[!#:P;H!#:P,\!#:P~!#:P@G7!#:Pk{!#:P~!#:P&I!#77%]!#:P0wO2SM^!#:P-4IO2SM_O6SM`!#35+LH!#:P0HQ2fQM^!#:P2^!#QO/M!$1H%Ma!#:[$b!#7~+a!#:[A_!#:[2!sn$c!#4b0c!#:Vi!tf0!vE%dO2SMe!#:V%!sF0!#:V1fQ;VQMbQMe!sn3`O2SMg!#:V%b!#:VJdQMg!#:VcaQMa!#:V&a!#:V9f!#:V~!#:V'>!#:Vr!#O/%!x}$h!x}1h!#:a~!#:aWB6QKMQKdg03jeSMi!$'Tdp+04LQM[QM`!#5x4!4'w$M\Q!?]O/LH!|q,!$4w~>!,lH1!{%6!#h[-!#WX$!'ML+F!7#o$Mj!#Wf%SMk!sS&!s/+!s\/!/#a+Ml!sN'l!sN3!5I&49:!'NR'!sd&m!sd3!tF,m!s/4k!sS4!se5!sn5!s/>l!s/F!sn|!vF,!5/\,M!'@H+SM!4SI&!s/?!u#k!t:F!u#5!'OO+:!u0&!u2+o!sv=o!s/4!u25!sJ5!u25!sJ5!t:8!#_o+!s$~!s$DSM!-&^+!9Xa~8H!7/f$MqQ!80?-!saG:y!:GU$MrQ8!70I/SMs!$@wC!u#\9p!80-$Mt!u#N!tq%!9Pm'O7SMu!tqw!tc%!9=5,!sS@q!tc4v!vV~!,H7&;1O3SMw!s-&x!vdTMw!u#-y!vdxx!vdT!tc0z!tc}!wt+!xvG!tc0!-ocC!$IgV!1__$!t6+!3dK$M!-p2C!-OW~!-OW+!u0@!4xj$!751+M}!#RwM!sH:!6j2a!'5:$M!'N_H9!z5$!4y?'O!-Q$3O!'G&r!-Q2W!4S^'0!74$$!2f~&nf6!;%e%!#M/$~!sP&@v!1Cv$!sI$7!sI%6!sI$N!0gD$7Q::!$=}$!#}~%<j!3f/$O2SN1!t>+!4y=$6O2SN!sg$!2Jg'nf9!9X-$N!#NQ$N3!sZ06f7O2SN4f7O2f!4UZ+4!'G~$N4!sZ%5!sZ07f8O2SN6f8!4VU+!74O$IO2QN!u5&7!#KY%!75|&!5tK$=O2SN8Q!'Go$?O2SN9Q!-Eo$AO2SN:!#L6&kf>O2fCO2SN;!vF$yQ29f>!'GH%SN<Q@q!v;$<!sl%!:K|+!s%%f=f>O2SN>!#L{$N!,Sn/Qf?f@O2SN!+Il$f?QN!6lpT!s+G!#Mo7!s+$!-V'Gf!/W3<!/W-0!#L9$!$q>4fAfBfCfDfE!4|4$!11x+5p+04Ep!%%r'!+v8%HSNA!#O\+!$Us~!#NM&]!#NM0KIO2O2eQM^!#X4$!#O|_!$Se%!#O|$LiQMY!$?B/!tP%Lj!tP11zO2SNB!$;`'NC!$]v~!$]v,2!'EbV!#@-c!7DT%ND!s-$!#>F/SN!'E{A!4$X$N!#7:+!#8]_!+xp$N!'XdH9eQ!0,Y-O7!'GDX!xq%Hof0O2SNFQ!4%F$H!$Mc$!sC%FDQ1Q!7b6%NG!#37$2QDX!#37/!~G2!,#y/1SfF!:HU~!:HU,!|d'FF!{:%NBO2eSNHQMWQMX!|]c!$\W%!#Y[%KQMP!#Y[;L!#Y[19!#Y[~!#Y[R!#OPO!#MqD!#LHD!#K,D!#IND!#H3D!#FpD!#F#~!#F#N!#ER~!#ERI!+>j$!#ERO!/Dz'!#ER~!#ER^M~QN0QN1QN3QN5QN7QN8QN9QN:QN;Q!#Ai$!#A_1N!$tR,SNI!#A[,!#AR,I!#AR~!#ARZQ!#@7~!#@76M!#@71D!#@7%N!$+z$!#6X_!$kD%!#@7+I!#@7+NCQNHQMGQMH!t5c!$kf%!t5&|QM7!#7g:L}!#7g18!#7g~!#7g~!#7g~!#7g~!#7g~!#7g~!#7g~!#7g-!+gm$!#7gO!1rj'!#7g~!#7g~!#7g/NI!#7J->!#7J~!#7J~!#7Jo4!#7J1?!#7J%5!$T,$!#6;_!$z6%!#7J'Lo!#7J2LmQLn!t5ap!$zX0LQLLQLQ!#Ql6!#:,13SO2SNJ!#7J~!#7J-!zr,!#Qik!#P{B!9u:$!#P{j!,}N$!#P{O!3<]'!#P{]!#Pq$8c!#Pq0EoQ!#Ph,=!#PhI!$uK+D!#Pm~!#Pm5Ev!#Pm%JO2eQLN!$}K$B6!%tK&!#\E'!%tM@!sM$O5SNK!%tR-!s<%3SNLO!&7I%B6QNKQNLp+04Hp+04GO4O4OC!s$/QB6QKPQKcg03l=SNMQ1=Q!%t}$!&M:'P!&M:eM!&M:@M!&M:HNNg03l[SNOQJCQ3;O2O2O1QKOf!s4$1Q5;!u6$OO2O!uN$!&DD$!%wB'NO1O1SNP!s;$IQ1=!&uo$!sC%O!&3W$pB013N!sp&NPO2Q1JfH!t;$f0O!zs%j!vU$RQKbQ!vP&Q!vP&NNQ!tk&=!tk&3@f!s4$!tk'3@O2SNQO!sg$!tn%3@!t_/3@!tS+NQ!tK&=!tK4TQKa!tK'S!tK4B!tK&1if!s4$!tK'1iO2SNRO!sg$!v;&i!v+0i!tK,R!tK&B!tK4VQK`!tK'U!tK4!$FJ%Q3Gf!s4$!up+GO2SNSO!sg$!up&G!up0G!tK,S!tK&D!tK4XQK_!tK'W!tK4I!tK'Lf!s4$!tK+LO2SNTO!sg$!tK&L!tK0L!tK,T!tK&I!tK4ZQK^!tK'Y!tK4N!tK'Vf!s4$!tK+VO2SNUO!sg$!tK&V!tK0V!tK,U!tK&N!tK4\QK]!tK'[!tK4Y!tK'Zf!s4$!tK+ZO2SNVO!sg$!tK&Z!tK0Z!tK,V!tK&Y!tK03\Q3cfAf1g03m_f1Q3aQ3aQ5Of0O5O2i3V2Hr!si$!#CR$0O!-rI5i3W3A!;g`$3Wi3X3A!+1I%Xi3Y3A!+1I%Yi3Z3A0!s@%Zi3[3A0!s@%[i3\3A0!%x'$\!sz']3Hms!s9$!1CJ$c!s2%i3^4__r!s4%^!ti$]i3_4Hinv!s4$_!0y2$n211100001012!s/$0!$@D$ci3`3Hf!uL%`!sSEa2HR!sR$a!sRC!s+$!<h'%n20!sL-123000i3b1e!u-$bi3c5Hacc!uW%ci3d4Hac!uK%di3e4Hsok!s4$ei3f3Hfb!s3$fi3g3Hv!s3%gi3h5Hpin!sk%hi3i4Hsc!ve%ii3j4Hsc!%|0$!<b$Po!&J&$3m!&MN[Dp+03n!&Iq&3l!<OR@k!&MN>!sc$!&MN_1!&HPP!s-&2O2ei3k3_H!s6$3ki3l2A6!s2$l!xR+0!yL;m2A5!sR$m!sREn3_H!'C4$n!sSEo3_H!s3$3o!z$7!sS1p2_H!sR$p!sREq2A!tS%q!sREr2A!tR%r!sR?2!sR$s3MZm!zD$si3t2T!~_%t!vs'u3SST!s3$u!tFEv3SPB!sS$v!sSC!vn2!sL?o!sLH!vaFw3SSS!sS$w!sSEx3RTC!sS$x!vcEy4Q24!w9%yi3z4_H!6y@$3z!#4C'!yH<{3_H9!sS${!tdE|3_H8!sS$|!sSE}3_H7!sS$}!tU+!sS<~3_H!|M%~!t$D403_H!|N$40!t$D413_H4!sS$1!sSE23_H3!sS$2!xeHk!z#Q1!z#n1!x};433C!#<^$43i443C!#<^$44i453C4!sM$4!v]%2i462MP!s2$6!w>E72M!{#$47!v;w!}<~!}<,483Hs!sS$48!vhE93HC!s`$49i4:3HGR!s3$:i4;2MF!s2$;!tAE<3HAG!sS$<!sSE=3HRD!sS$=!sSE>3HRC!sS$>!sSC!sF+0!v^=!|0,!sL@2!sLG!xl-!sL?!xl~!xl1!x?%?3HS!~>%?i4@3HRZ!s3$@!tzCi4A2HB!sR$A!yM+0!t4;B3HHI!|u$Bi4C3Hfl!s3$Ci4D3HFK!s3$Di4E3HKF!s3$Ei4F3HIN!t/$Fi4G4HOUT!s4$G!tiEH5Hstrm!sU$H!yKEI3H!#;m$4I!sSEJ3HH!zM%J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2H!#4#$M!sREN3Hsp!sS$N!x~EO3Hgz!sS$Oi4P3H!;cZ$4Pi4Q3Hp!sz$4Qi4R3P2!#60$Ri4S3P2!#9G$Si4T3P18!s3$Ti4U3P!#<g$4Ui4V2P9!s2$Vi4W3P27!s3$Wi4X3P21!s3$Xi4Y2P2!s2$Yi4Z4H176!s4$Zi4[4HSPL!s4$[i4\4HFRM!s4$\i4]3HA!#4,$]i4^3HDI!s3$^i4_5regs!tS%_i4`1X!s1$`pB012mi4a2m!tJ%ai4b4regs!s4$bo").
Qed.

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

(* the record walks' stops: the record blocks' ends, D_EXB, the epilogue, crc32 *)
Definition dgCB : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0xab8)); (addr! (AddrA.f_deflate + 0xc00)); (addr! (AddrA.f_deflate + 0xdc0));
       (addr! (AddrA.f_deflate + 0xef8));
       (addr! (AddrA.f_deflate + 0xf74)); (addr! (AddrA.f_deflate + 0x1104)); (addr! (AddrA.f_deflate + 0x29d0));
       AddrA.f_crc32] [].

(*           speed (proof only,          's side_fast): the shadow-address bound goals first, by the lemmas above;
   side_closerB for the rest and as the fallback *)
Local Ltac side_fastB :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closerB ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closerB ]
  | |- _ => side_closerB
  end.
Local Ltac run_genB pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCB in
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
(** * The record path's remaining Section facts *)
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: the header crc's call is crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the earlier files' pieces at this Section *)
Local Abbreviation gz57_preS := (gz57_pre ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKW).
Local Abbreviation crc0_callS := (crc0_call ROM mem S p zp ds flush ra sp RNG K HA HF CRCNF HROMI HKW).
Local Abbreviation gzr1S := (gzr1_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr2S := (gzr2_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr3aS := (gzr3a_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr3bS := (gzr3b_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation gzr4aS := (gzr4a_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation callcS := (call_crcPD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation gzr4bS := (gzr4b_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation gzr5S := (gzr5_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).

(** * The record state, piece by piece, is Defl6x_1.gzx_st *)
Definition gzrY2 (X : deflate_state) : deflate_state := put_byte (gzb_st X) (gzr_flags gzh).
Definition gzrY3 (X : deflate_state) : deflate_state := gzr2_st gzh (gzrY2 X).
Definition gzrY4 (X : deflate_state) : deflate_state := put_byte (gzrY3 X) (gz_xflA (gzrY3 X)).
Definition gzrY5 (X : deflate_state) : deflate_state := gzr3b_st gzh (gzrY4 X).
Definition gzrY6 (X : deflate_state) : deflate_state :=
  if gzh_hcrc gzh =? 0 then gzrY5 X
  else set_strm (gzrY5 X) (cset_adler (ds_strm (gzrY5 X))
                             (crc32_upd (cs_adler (ds_strm (gzrY5 X)))
                                (arr_slice (ds_pending_buf (gzrY5 X)) 0 (ds_pending (gzrY5 X))))).

Lemma gzr_eqA : forall X, set_status (set_gzindex (gzrY6 X) 0) EXTRA_STATE = Defl6x_1.gzx_st gzh X.
Proof.
  intros X. unfold gzrY6, gzrY5, gzrY4, gzrY3, gzrY2, gzr3b_st, gzr2_st, gzb_st, gz_xflA, gzr_flags,
    Defl6x_1.gzx_st, Defl6x_1.gzx3_st, Defl6x_1.gzx2_st, Defl6x_1.gzx1_st, Defl6x_1.gzx_flags, Defl6w_4.gz_xfl.
  rewrite Defl6x_1.status_gzindex_comm.
  destruct (gzh_hcrc gzh =? 0); cbn [negb]; [reflexivity|]. unfold crc_pending. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma gzr2_keep : forall h Y, ds_pending (gzr2_st h Y) = ds_pending Y + 4 /\ ds_gzhead (gzr2_st h Y) = ds_gzhead Y
  /\ ds_level (gzr2_st h Y) = ds_level Y /\ ds_strategy (gzr2_st h Y) = ds_strategy Y
  /\ ds_strm (gzr2_st h Y) = ds_strm Y.
Proof.
  intros h Y. unfold gzr2_st.
  rewrite !DeflateSetters.pending_put_byte, !DeflateSetters.gzhead_put_byte, !DeflateSetters.level_put_byte,
    !DeflateSetters.strategy_put_byte, !DeflateSetters.strm_put_byte.
  repeat split; lia.
Qed.

Lemma gzr3b_keep : forall h Y,
  (ds_pending (gzr3b_st h Y) = ds_pending Y + 1 \/ ds_pending (gzr3b_st h Y) = ds_pending Y + 3)
  /\ ds_gzhead (gzr3b_st h Y) = ds_gzhead Y /\ ds_strm (gzr3b_st h Y) = ds_strm Y.
Proof.
  intros h Y. unfold gzr3b_st. cbv zeta. destruct (gzh_extra h);
    rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.gzhead_put_byte, ?DeflateSetters.strm_put_byte;
    (split; [first [left; lia | right; lia] | split; reflexivity]).
Qed.

Lemma gzrY6_0 : forall X, gzh_hcrc gzh = 0 -> gzrY6 X = gzrY5 X.
Proof. intros X HC. unfold gzrY6. rewrite HC. reflexivity. Qed.

Lemma gzrY6_1 : forall X, gzh_hcrc gzh <> 0 ->
  gzrY6 X = set_strm (gzrY5 X) (cset_adler (ds_strm (gzrY5 X))
                                  (crc32_upd (cs_adler (ds_strm (gzrY5 X)))
                                     (arr_slice (ds_pending_buf (gzrY5 X)) 0 (ds_pending (gzrY5 X))))).
Proof. intros X HC. unfold gzrY6. rewrite (proj2 (Z.eqb_neq _ _) HC). reflexivity. Qed.

Local Ltac gzr_splits := repeat match goal with |- _ /\ _ => split end.

(* a register back through the runs' kept-register facts, to the first run's input or to the run that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
(*           (proof only): the register's entry in the In-disjunction picked structurally (left / right + reflexivity)
   before tauto, which stays as the fallback *)
Local Ltac disj_refl := first [ (left; reflexivity) | (right; disj_refl) | reflexivity ].
Local Ltac kreg H := chase; first [ assumption | apply H; cbn [dreg_of app In]; first [ disj_refl | tauto ] ].

Lemma gzr_stg :
  STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X <> 0 /\ P_GZRA ds X) (stg_gz gzh) (fun _ => D_EXB)
    (Q_HDRA ds).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E57 & GN0 & HP).
  pose proof HP as (EG & Hlv & Hsg & Hp0 & HPBL & HSI). rewrite HGd in EG.
  pose proof HGX as (G0 & G80 & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HAFD as (HAF & HFRM & HSPL & (_ & H144g) & HHP).
  pose proof (H144g eq_refl) as H144.
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF.
  (* the model: the stage's state is Defl6x_1.gzx_st, and the pending-buffer facts at it *)
  assert (Estg : stg_gz gzh X = (Defl6x_1.gzx_st gzh X, None))
    by (unfold stg_gz; exact (Defl6x_1.gzx_st_eq gzh X GN0)).
  pose proof HSI as HSI0. rewrite Hp0 in HSI0.
  pose proof (Defl6x_T0.SI_gzx_st ds gzh X HSI0 Hp0 HPBL) as HSIX.
  pose proof HSIX as HSIY. rewrite <- gzr_eqA in HSIY.
  destruct HSIY as (_ & _ & _ & _ & HadY & HbY & _).
  rewrite DeflateSetters.strm_set_status, DeflateSetters.strm_set_gzindex in HadY.
  rewrite DeflateSetters.pending_set_status, DeflateSetters.pending_set_gzindex, DeflateSetters.pending_buf_set_status,
    DeflateSetters.pending_buf_set_gzindex in HbY.
  assert (Gp1 : ds_pending (gzb_st X) = 3)
    by (unfold gzb_st; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  assert (Gg1 : ds_gzhead (gzb_st X) = G)
    by (unfold gzb_st; rewrite !DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; exact EG).
  assert (Gl1 : ds_level (gzb_st X) = ds_level X)
    by (unfold gzb_st; rewrite !DeflateSetters.level_put_byte, DeflateSetters.level_set_strm; reflexivity).
  assert (Gs1 : ds_strategy (gzb_st X) = ds_strategy X)
    by (unfold gzb_st; rewrite !DeflateSetters.strategy_put_byte, DeflateSetters.strategy_set_strm; reflexivity).
  assert (Ga1 : cs_adler (ds_strm (gzb_st X)) = crc32_init)
    by (unfold gzb_st; rewrite !DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm;
        apply DeflateSetters.cs_adler_cset_adler).
  assert (Gp2 : ds_pending (gzrY2 X) = 4) by (unfold gzrY2; rewrite DeflateSetters.pending_put_byte; lia).
  assert (Gg2 : ds_gzhead (gzrY2 X) = G) by (unfold gzrY2; rewrite DeflateSetters.gzhead_put_byte; exact Gg1).
  assert (Gl2 : ds_level (gzrY2 X) = ds_level X) by (unfold gzrY2; rewrite DeflateSetters.level_put_byte; exact Gl1).
  assert (Gs2 : ds_strategy (gzrY2 X) = ds_strategy X)
    by (unfold gzrY2; rewrite DeflateSetters.strategy_put_byte; exact Gs1).
  assert (Ga2 : ds_strm (gzrY2 X) = ds_strm (gzb_st X)) by (unfold gzrY2; apply DeflateSetters.strm_put_byte).
  pose proof (gzr2_keep gzh (gzrY2 X)) as (Gp3 & Gg3 & Gl3 & Gs3 & Ga3).
  change (gzr2_st gzh (gzrY2 X)) with (gzrY3 X) in Gp3, Gg3, Gl3, Gs3, Ga3.
  assert (Gp4 : ds_pending (gzrY4 X) = 9) by (unfold gzrY4; rewrite DeflateSetters.pending_put_byte; lia).
  assert (Gg4 : ds_gzhead (gzrY4 X) = G) by (unfold gzrY4; rewrite DeflateSetters.gzhead_put_byte; lia).
  assert (Ga4 : ds_strm (gzrY4 X) = ds_strm (gzrY3 X)) by (unfold gzrY4; apply DeflateSetters.strm_put_byte).
  pose proof (gzr3b_keep gzh (gzrY4 X)) as (Gp5 & Gg5 & Ga5).
  change (gzr3b_st gzh (gzrY4 X)) with (gzrY5 X) in Gp5, Gg5, Ga5.
  assert (Ga5' : cs_adler (ds_strm (gzrY5 X)) = 0)
    by (rewrite Ga5, Ga4, Ga3, Ga2, Ga1; reflexivity).
  (* the GZIP test and the call's set-up; zlib 1.4: SP + 152 := S + 56 and SP + 32 := S + 76 on both memories *)
  destruct (gz57_preS regs regs0 m1 m X HDI HAFD HREG E57) as (R1 & Hms1 & A1 & A2 & A11 & A9 & A19 & Hfr1).
  set (bs := Z_to_le_bytes 8 (S + 56)) in Hms1. set (bs2 := Z_to_le_bytes 8 (S + 76)) in Hms1.
  assert (Lbs : Z.of_nat (length bs) = 8) by (unfold bs; rewrite length_Z_to_le_bytes; reflexivity).
  assert (Lbs2 : Z.of_nat (length bs2) = 8) by (unfold bs2; rewrite length_Z_to_le_bytes; reflexivity).
  set (ma0 := wbytes m (zw (SP + 152)) bs) in Hms1. set (ma := wbytes ma0 (zw (SP + 32)) bs2) in Hms1.
  set (m1a0 := wbytes m1 (zw (SP + 152)) bs). set (m1a := wbytes m1a0 (zw (SP + 32)) bs2).
  assert (HDIa0 : DI m1a0 ma0 X) by (eapply DI_st_topD; [eassumption | exact HDI | unfold DEFL_FR6a; lia | lia]).
  assert (HDIa : DI m1a ma X) by (eapply DI_st_topD; [eassumption | exact HDIa0 | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa0 : AF ma0) by (eapply AF_wbytes_topD; [eassumption | exact HAF | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa : AF ma) by (eapply AF_wbytes_topD; [eassumption | exact HAFa0 | unfold DEFL_FR6a; lia | lia]).
  assert (HFRa : FRMSD sp ma regs0 /\ SPLD S p flush sp ma /\ SPLD176 S sp ma).
  { assert (HB0 : 0 <= sp - 336) by lia. assert (HB1 : sp - 336 + 336 <= 2 ^ 64) by lia.
    split; [unfold FRMSD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HFRM|].
    split; [unfold SPLD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HSPL|].
    unfold SPLD176, DEFL_FR6a. split.
    - apply cell_write_other; [apply cell_write_same; [lia | lia] | first [lia | cbn; lia] ..].
    - apply cell_write_same; [lia | lia]. }
  assert (H144a : SPLD144 p sp ma).
  { unfold SPLD144, DEFL_FR6a in *.
    apply cell_write_other; [apply cell_write_other; [exact H144 | first [lia | cbn; lia] ..]
                            | first [lia | cbn; lia] ..]. }
  (* crc32(0, Z_NULL, 0) *)
  destruct (crc0_callS R1 m1a ma X ((waddr! (AddrA.f_deflate + 0x8c8)) : word) HDIa HAFa
              ltac:(rewrite A1; apply bv_eq; vm_compute; reflexivity) ltac:(apply ret_ok_even; reflexivity) A2 A11)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & B10 & B2 & Hfr2).
  pose proof (frame_DI2S m1a ma M2 X X regs0 HDIa HDI2 HFRa) as HFR2.
  (* adler := 0, 31 / 139 / 8, the gzhead load; s1 / s10 := the shadow of strm + 96 / strm + 96 *)
  destruct (gzb_blkR R2 m1a M2 X regs0 HDI2 HAF2 (proj1 HFR2) (proj1 (proj2 HFR2)) (proj2 (proj2 HFR2)) B2
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) B10 ltac:(kreg HREG)
              ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(lia) ltac:(lia) ltac:(rewrite EG; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & C11 & C10 & C13 & C14 & C15 & C9 & C26 & Hfr3).
  rewrite EG in C11.
  (* R1: the flags byte *)
  destruct (gzr1S R3 m1a M3 (gzb_st X) regs0 HDI3 HAF3 HFR3
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              C11 C10 C14 C15 ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & Hfr4).
  (* R2: the time bytes *)
  destruct (gzr2S R4 m1a M4 (gzrY2 X) regs0 HDI4 HAF4 HFR4
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
              Gg2 ltac:(lia) ltac:(lia) HPBL)
    as (R5 & M5 & Hms5 & HDI5 & HAF5 & HFR5 & Hfr5).
  (*      the extra-flags byte *)
  destruct (gzr3aS R5 m1a M5 (gzrY3 X) regs0 HDI5 HAF5 HFR5
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & M6 & Hms6 & HDI6 & HAF6 & HFR6 & Hfr6).
  (*      os, and the extra length *)
  destruct (gzr3bS R6 m1a M6 (gzrY4 X) regs0 HDI6 HAF6 HFR6
              ltac:(unfold R3REGS; gzr_splits; kreg HREG) Gg4 ltac:(lia) ltac:(lia) HPBL)
    as (R7 & M7 & Hms7 & HDI7 & HAF7 & HFR7 & Hfr7).
  (*      the hcrc test *)
  destruct (gzr4aS R7 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7
              ltac:(unfold R4REGS; gzr_splits; kreg HREG) ltac:(rewrite Gg5; exact Gg4) ltac:(lia) ltac:(rewrite Ga5'; lia) HPBL)
    as (R8 & Hms8 & H4c & H4z & Hfr8).
  assert (Hag1 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1a).
  { apply agree_out_wbytes; [| lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia].
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  (* DeflStgA r2's item (f): the keep, from the same frame-only writes *)
  assert (Hkp1 : FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1a).
  { apply KeepA6a.keep_of_agreeA.
    apply agree_out_wbytes; [| lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia].
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  assert (Hms18 : mstepsF s6a_segs RNG (mkst regs (dstg_pc D_GZ) m s6a_rom) (mkst R8 (gzr4_pc gzh) M7 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
    eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. exact Hms8. }
  pose proof (Defl6x_T0.gzhead_gzx_st gzh X) as EGX. pose proof (Defl6x_T0.gzindex_gzx_st gzh X) as EIX.
  rewrite Estg. cbn [fst snd].
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [HC|HC].
  - (* no header crc: R5 *)
    assert (HCb : (gzh_hcrc gzh =? 0) = true) by (apply Z.eqb_eq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.
    assert (D13 : getr R8 13 = zw strm) by (rewrite (H4z HC); kreg HREG).
    destruct (gzr5S R8 m1a M7 (gzrY5 X) regs0 HDI7 HAF7 HFR7 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG))
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & HFR9 & E26 & Hfr9).
    pose proof (frame144_DI2S m1a ma M9 X _ HDIa HDI9 H144a) as H1449.
    rewrite <- (gzrY6_0 X HC), gzr_eqA in HDI9.
    exists R9, M9, m1a. split; [eapply mstepsF_trans; [exact Hms18 | exact Hms9]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI9|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF9|]. split; [exact (proj1 HFR9)|]. split; [exact (proj1 (proj2 HFR9))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR9)) | intros _; exact H1449]|].
      eapply DI_heapD; [exact HKM | exact HDI9].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
  - (* the header crc: crc32(adler, pending_buf, pending), adler := it, then R5 *)
    assert (HCb : (gzh_hcrc gzh =? 0) = false) by (apply Z.eqb_neq; exact HC).
    unfold gzr4_pc in Hms18. rewrite HCb in Hms18.
    destruct (H4c HC) as (H1 & H10 & H11 & H12).
    rewrite (gzrY6_1 X HC) in HadY, HbY.
    rewrite DeflateSetters.strm_set_strm, DeflateSetters.cs_adler_cset_adler in HadY.
    rewrite DeflateSetters.pending_set_strm, DeflateSetters.pending_buf_set_strm in HbY.
    destruct (callcS R8 m1a M7 (gzrY5 X) ((waddr! (AddrA.f_deflate + 0xf60)) : word) HDI7 HAF7
                ltac:(apply ret_ok_even; reflexivity) H1 ltac:(kreg HREG) H10 H11 H12
                ltac:(lia) ltac:(rewrite Ga5'; lia) HbY)
      as (R9 & M9 & Hms9 & HDI9 & HAF9 & _ & F10 & F2 & Hfr9).
    pose proof (frame_DI2S m1a M7 M9 (gzrY5 X) (gzrY5 X) regs0 HDI7 HDI9 HFR7) as HFR9.
    destruct (gzr4bS R9 m1a M9 (gzrY5 X) regs0 _ HDI9 HAF9 HFR9 F2 ltac:(kreg HREG) ltac:(kreg HREG)
                ltac:(kreg HREG) F10 HadY)
      as (R10 & M10 & Hms10 & HDI10 & HAF10 & HFR10 & H13 & Hfr10).
    destruct (gzr5S R10 m1a M10 _ regs0 HDI10 HAF10 HFR10 ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG))
      as (R11 & M11 & Hms11 & HDI11 & HAF11 & HFR11 & E26 & Hfr11).
    pose proof (frame144_DI2S m1a ma M11 X _ HDIa HDI11 H144a) as H14411.
    rewrite <- (gzrY6_1 X HC), gzr_eqA in HDI11.
    exists R11, M11, m1a.
    split; [eapply mstepsF_trans; [exact Hms18|]; eapply mstepsF_trans; [exact Hms9|];
            eapply mstepsF_trans; [exact Hms10 | exact Hms11]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI11|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF11|]. split; [exact (proj1 HFR11)|]. split; [exact (proj1 (proj2 HFR11))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR11)) | intros _; exact H14411]|].

      eapply DI_heapD; [exact HKM | exact HDI11].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kreg HREG |]).
      destruct Hin.
    + exact (conj HSIX (conj EGX EIX)).
Qed.

End Walk.
End FXG.
