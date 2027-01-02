(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 c6eb2705006dfd1fd96705397547e530 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): after the copy loop's inline
   flush_pending (+0x25d0): output still pending -> the shared +0x1480 [l4_ret]; else left -= copy and the back edge
   to the loop head (+0x236c) or out to the final copy (+0x14dc) [l4_go]. On DGzA_1's kit, the EXTRA head
   (                     ), DGzA_9's spill cells and DGzA_J's loop spills. NEW. *)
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
Ltac2 kr_t_DGzA_N () := KReplay.lz_vm "#$wIC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!s}g:!tv&A6a4AF6a!wb25Logic3and!v5i!u<+5FRMSD!syp4SPL!sxq7SPLD176!s{g6DGzA_95EXSP0!sws2!w}82eq00C8!|YUPropExec4getrK!~/D!#3D=1Z!#3=-!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3subC!#3sq:ds_pending!v7@1!td<2le!tcsC!tc,_buf_size!tN>t!vP=pow!#5wp<region_facts!tF=add!xyY8DSLayout8p_windo!x}>mul!w@s9ds_w!w6%!u5a6p_prev!slehead!u\s<ds_hash!u_g=p!zi/!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_ou!}'=6of_natC!#Ao;length!#4xscs_out_rev!t%s7ds!vW%!zFscs_avail!vn$!w\a5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#>D9x00I!v$U4LibA5ExecF7mstepsF!#D2h6Segs6a8s6a_segs!#@0_mkst!tcn7s6a_romC>!syfDGzA_N3FXG4Walk5l4_pc!#9r<div!#M0;4bool00!{7Y9!#AB$Tac6reg_inK!t5<list!#C83!sF31K!tuA2!#>^p5dsh_K!#L[q6dka_fr!txq9dsh_flush!t|whiC;!s|a7!#5-$A:HIGHMEM_LO!yhV3D6S@DeflSlow6_1_free6wf_lbs!vnq6dsh_w!#IxY7BitsLib2BR!#U#qFd!swrRZ!#EKw!#Fj$!#=Oup!#>Oyhea!#IZY6MemRel5cells!#4M;3na!#54>!sE$1!#>-qge!#?mb;zsl_scalars!sqb9zsl!#>i$!{$g!x-$BlkApi6a:zsl_outA!#]-h!~c-RZmisc!s{q3CST!uyt5rod6a!{#`9!s7$_o!wgi!uf-GDo!tg`6mappedC!#aU7notK!#fRB2!#7l`6BR!#IH]!#Nl&;d!|Yd!sq':dsl_arrays!#38e9TreeM!s0$tree_len!toc9dsl_pendA!sob8dsl_SIZE!zQg8RtCellsA9rt_c!s0$!#@dcShadowA4shz0!#@^Y3DS68ds6!u^%!#6c`8z!vN'!uOj3shz!src6StackA8stk_!vF$!x:b5AUB218Ck6aStmt<ck_tabs!t&h!#F{14rwin!szr!#bR%s_amem!#G}j8amem_rng!#7bp8!#6y$_iC4!#PI%9micromega;ZifyClasses;rew_iff_rev!#7N2Peano2lt!siB5mkrelI!#AW?0!#Qx24Znat5Nat2Z6inj_ltK!#nL:1!sb>9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#SZ:>pow_po!t#'I!#nH<0!sj<:pow!sf+!tg4:ZM!vg,!s_$!x^$!#{'=!#SJ$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#XeA1!sxA=!sx0C!xo<4find!#g0;3fs!#gM,5Lists7ListDef3nth!x;=prod00!#Uf^!#G-%_free3ZRFK!t:A1!u;=snd!#xh@;bv_unsigne!#T;g4DS6a<ds6a!#n9&!#GT_4cell!#GR76eq_in!#RD`:fields_nth!#FCfl!s1$!#DSfvals!zw+!z:%4List9nth_error!#6d;8ltb_spec!z_<8BoolSpec!#7R=3ltbK!{d:6Forall02I!wBY!#ds$8sidecond!#ecZ!sn+c_deno!w>Z!#fQ+3mkE!|W=app!t/c6NoVals!smc2F!#i4c3F0'K!x'i5!snY!$,+,4expr02!snj3!snj:!snj1!w-j1K!$?n?5Instr;branch_!sXZ!x:k;!snj4!{Nc=symex_read_le!#9=78!#9=$_!#6O<6modulo!sF<9mod_small!sI<7div_mod!sG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#A\4!#L=-9and_morph!sOB6eq_iff!w19!#Mi$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#NgDappK!#E#?!#KV/2!#G^C5Psatz06!sOK!sxL5!sOK7!uFN1!s{K4!#Jr=3Pol!$?dA3!#Nf?!sDA2!#NfE8!sJF5!#LbH3!#MTD!t`G7!t<I!#NjE!t_F5!t_F6!smE7!sIE4!t8F3!#Uw75False!#U$3!#W|%or!$GJ`3rdnC!#9ob2ed!#kGC1!$Ui:?!s<26BvBase=bytes_le_to_Z!#]ig!#cV$Sym6sh0_rd!#HyB1!#H1_9scs!#H2h=!t^%_of_rev!#]t73and!t~[!t7,7pins_okI!#?ph0!yoevv!uJc8vb_go!#J`e8f!soj7rg!so$!#Oo_6!#gh$00K!slg!{Pa7flat_ok!sk`6sok_ok!~Gg!$:X%:sh_top_leS!xjd!wy&!xjW!$?o,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x#\!sl'8run_accs!zI`3cfg01!{z`5aview!$?Md;entry!$eC$!v9a<symexF!#ev%!uR_9sym!$f}%!vCa6s!uT$!$GzW!t]8!#\w`3run!$iE=N00!#e`@5bv_eq!#4m`regs!#4md_reg!#8jdchanged!sndsr_pi!$'KZ!|^'sr_id!v5ainv!vyc4s_pc!sh`9mem!#Bi^!v-+_log!#yT9x!#mg3!#Xy+tra!wQb6s!$<y]!y,,:!$MW$_sub".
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

(** * After the loop's inline flush_pending (+0x25d0), output still pending: on to the shared +0x1480. zlib 1.4
    (                  , a14.dis +0x259c .. +0x25c0): sh(&s->pending) / &s->pending from SP + 192 / 200; before the
    branch a2 := &s->last_flush (SP + 32, the shared +0x147c stores through it) and s3 := &s->gzhead (SP + 152) *)
Lemma l4_ret : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  getr regs 2 = zw SP ->
  ds_pending Y <> 0 -> 0 <= ds_pending Y < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x259c)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x147c)) : word) m s6a_rom)
    /\ getr R 12 = zw (S + 76)
    /\ (forall r : reg, reg_in r [10; 12; 19; 22; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 Hp0 Hp63.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_mE HDI HAF.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40.
  pose proof HFR3 as (_ & HSPL & H176).
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & _ & _ & Q192 & Q200 & _).
  pose proof H176 as (Q152 & Q32).
  unfold cell in C40, Q192, Q200, Q152, Q32.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  run_genC_open ([(2, EVar 33%nat)]) 20%nat
    [true; false]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 40)); RVal (EVar 36%nat); RVal (EAdd (EVar 32%nat) (ELit 76));
     RVal (EAdd (EVar 32%nat) (ELit 56))]
    [(36%nat, 2 ^ 63)] [ds_pending Y].
  6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  1: tail_route.
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-L4R" g; fail end.
  exists R. split; [exact Hms|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
Qed.

(** * After the loop's flush, nothing pending: left -= copy; more than room -> back to the loop head (+0x236c),
    else out to the final copy (+0x14dc, s4 = a1 = 0). zlib 1.4 (                  , a14.dis +0x259c .. +0x25fc,
    +0x2bb0): left is s11 and the trip's copy s1 (64 bits); more than room -> the loop head +0x2350, else +0x2bb0
    (s4 := 0) and on to the final copy at +0x14d8; nothing is stored *)
Definition l4_pc (Y : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size Y <? lft then ((waddr! (AddrA.f_deflate + 0x2350)) : word)
  else ((waddr! (AddrA.f_deflate + 0x14d8)) : word).

Lemma l4_go : forall regs m1 m Y (regs0 : bvmap 5 word) lft c,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> EXSP0 m -> EXSP2 m ->
  getr regs 2 = zw SP -> getr regs 27 = zw lft -> getr regs 9 = zw c ->
  ds_pending Y = 0 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c <= lft -> lft < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x259c)) : word) m s6a_rom)
      (mkst R (l4_pc Y (lft - c)) m s6a_rom)
    /\ getr R 27 = zw (lft - c) /\ getr R 25 = zw (S + 40) /\ getr R 11 = zw 0
    /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw (S + 56)
    /\ getr R 26 = zw (p_strm p + 32) /\ getr R 12 = zw (ds_pending_buf_size Y)
    /\ (lft - c <= ds_pending_buf_size Y -> getr R 20 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12; 19; 20; 22; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_N ()) [] "#6^Qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nQ1>g005NS1CQ1Cg005lS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007=S1Ef5f4f3O<g008TS1F!sY>Q1Ef5O8g009hS1Gg00:CS1H!sF$f6f4O3Q!s<$;VS1I!sn,5flush!sL&O5g00<hS1J!sG%!s;%3O2O2g00>=S1K!s?,7O3g00?NS1L!te-spf8O4g00@_S1M!vT%A9S1Nf;g00B:S1OQ!w^$B]S1P!wL/Qg00C;S1Rg00CWS1SQ15Q1QO2dO3!tN$D:S1Tg00E>S1U!t9$Q!sh&!s%+1!s+$!xj$VO1!s$%S1W!s,%XO2S1YO1S1ZO3Q!tk$Q1Nf<Q!ta$!sr$1!si'1!te+[O1S1\O1S1]O1S1^Q1RQ!tj&^!tj&Q1Tf7O1!s{/=!s{1!yx$_O1S1`!sf-`!sf8Cg00E[S1af;O1g00G6S1b!x+'GTS1cQ1bg00H0S1df<O1!v;$ITS1eQ!s7%g00J0S1fQ1Q!uL-1!uL/gO1S1hO1S1iO1S1jO2S1kO2O2Q1GQ!t0$f:O2Q1cf:f;!s>%ef<Q1k!t;$JM!{-C!ym+ra!z`/p,2HHO<!t3$GQ1cp,1K!sF$O2S1l!s7$!xE$!u1/!to$mO1S1nO2S1oO2O2S1p!sj+Q1bp,1SO2S1qQ1cg00KhS1rp,1S!y6:!s++1!yB&sO1S1tO1S1u!yL'!yT,vO2S1wQ1oO2S1xO2S1y!tJ'e!wP%LES1zp,1pO1!vR$Q1rQ!s7'g00MMS1{Q!{F$MjS1|!vA$O1O2S1}O2Q!uH'~!uH/g00ODS20!s|2!s7'Q!s`/21!s`2PJS22!s`3!s7&Q!tY'QPS23!tY,24!sw-5!sw2RmS26!sw'S27!sz'6!sz+g00T:S28!sw&!w?$7!sT%9O2S2:!v^%2;O2S2<!t,2UYS2=!t,,>!t,'!s:&!x44g!w_$2?O1S2@O1S2AO1S2BO2S2C!t6&DO2S2E!t62V_S2F!zd$!v7/!s8'Q1rg00WeS2Gg00XES2H!}C%Xeg00Z@S2I!vM'!tu$JO1S2Kg00[XQ!sA2LO2S2M!vm+N!tS/]5S2O!tS-e!tS$!s8'g00^:S2P!tH%_L!t$3QO2S2R!t$+SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2Z!~2&pQ2Zg00`eS2[Q1>!s%$Gg00a?S2\g00bGS2]p,3RNGg00c[S2^p,2fxfEQ1OQ1<!wL4!|W+!|l8!s/%_O1S2_!wu%`O1S2aO1S2b!|s3!|{+2cQ1RO3S2dfCg00d\S2eO5Q!tY'0g00eoS2ffBQ1Uf@f?O2S2gO2fCQ2eO5O4!ua$!#7'&0!#7'&^!s|&hO2S2iQ1TQ2g!#6n$!sT7P!u:'[O1S2jO1S2kO1!si&lO2Q1TQ!#3f3VO1S2mO1S2nO1S2!zC$pO1S2qO3S2r!t8<s!t$+s!t$&bO1O3S2t!sY<2!s\$S2u!sa+v!tc'g00gIS2wQ2!#6C1!#8E$2xO2S2yO2S2z!x>7!s%A1!s%@m!xC;!s$;S2{!s,%|O2S2}O1S2~O3S30!uo;2_!ug'31!wL3!~f$32O2S33O1S34O3S35!va?\O1S36!sx+7!sx'!#3}0:O1S38O2S39O1S3:O3S3;!to<j!su+<O2S3=!sx$dfB!ug$!z+%cQ2g!s:'2!sl,1!sl-m!sl+>!y%03?!#E;$Q16Q15O1S3@Q1Mg00gfS3Ag00hFS3B!|3$iMS3CQ3@!ui-V!s|+DQ!sB%2s!s/&3<!s/'1!s/'>!sJ'v!s/'l!sA'7!s8'hg00imS3EQ3@O1O3!s$%S3F!s1'O3S3GO2g00jMS3HO3S3I!ui,2f1O2S3JQ1NfGf1O2O3!uV%i201rpB1120O2!s$3i211RpB0121O2f0!#5-$!vx$yQ2YQ!#52,Q2\Q!#5$&!#3H'IQ2dfGQ!#3\0Q2ffFQ1UfDfCO2S3KO2!sJ&!#3W-!#3?$3K!x9'!~3%!}^%!zs%!z/%!y6/!xq+F!xq03K!s:'2Q!xD+3@Q!v=+!v4%K!v4/!v/;!v&/!uy$1GQ1~Q2X!v&DMQ2dfK!v&6JQ1UfHfGO2S3LO2!sJ&!v&6L!v&XJ!v&1L!s:'!v&@O!v&S!uy$1GQ21Q2W!v&DQQ2dfO!v&6NQ1UfLfKO2S3MO2!sJ&!v&6M!v&XN!v&1M!s:'!v&@S!v&R!uy%1GQ25Q2V!v&DUQ2dfS!v&6RQ1UfPfOO2S3NO2!sJ&!v&6N!v&XR!v&1N!s:'!v&@W!v&S!uy$1GQ2<Q2U!v&DYQ2dfW!v&6VQ1UfTfSO2S3OO2!sJ&!v&6O!v&XV!v&1O!s:'!v&@[!v&S!uy$1GQ2EQ2T!v&D]Q2df[!v&6ZQ1UfXfWO2S3PO2!sJ&!v&6P!v&XZ!v&1P!s:'!v&@_!v&S!uy$1GQ2NQ2S!v&DaQ2df_!v&6^Q1Uf\f[O2S3QO2!sJ&!v&6Q!v&X^!v&1Q!s:'!v&@c!v&SNQ2Sg00jm!#U=ecQ1bQ1E!#N-%Ep,1KO!#\>$lA!t,^AO<Q1e!sw+g00mW!t|j!sO'O2S3RQ1c!s6'Q1P!#V-$3!~T$T!tD$no!u;cGQ1cg010EQ!#]l%!uH%S3U!vR$!#X`5tO1S3VO1S3!}%$XO2S3YO2g011X!tC$g012g!v+aO!#[P'PQ13O1Q!#U2'!#Qk$!#UA,!ti+9O1S3ZO2S3!{e$\O2faQ!#czKQ1Efgfffe!v3$g014<S3]Q2]Q!#Q0;!#Zg-!#Kg,2k!#K-/3!|C$S3_!s</!s9%`!t&:1Q!sT7aQ!#Rb>1Q!t7%!s^5bg015=!uq>O6S3c!v?1Q29fgffO;!v&%6NS3d!vgNhfgg017_S3effO1g0199S3f!s2&:QS3gffO1Q2IffO1O?!#3q&CQ1|!s?$!#]=+!#S+'CQ23!s[%3!sB-!s?%8!s?%!y:+3!#3[$!#6FCkQ2dfi!#6F5hQ1U!x{$2S3hO2!sJ&!#6F5h!#6FWh!wb$!#6F'h!s:'!#6F?m!#6FQ!z|%3`Q3aQ3bQ!xQ7ifh!xQ$Q!xLPkfjQ3efiO1Q3f!s,%g!s,$2Ifi!x=4i!x=>i!x=;i!x=8!twSlfkQ3efj!tw%!s,$g!s,$2Ifj!tw4j!tw>j!tw;j!tw5!z4DoQ2dfm!z46lQ1UfjfiO2S3iO2!sJ&!z46i!z4Xl!z41i!s:'!z4@q!z4S!wgOnfmQ3efl!wg%!s,$g!s,$2I!th$!wg1m!wg>m!wg;m!wg5f1!ttQpfoQ3efn!tt%!s,$g!s,$2Ifn!tt&g01;iS3jQ2]fp!#kE'!#:]&g01<lS3kg01=KS3!uX$PQ1CQ3efoO1O2g01=jS3m!s:/O7!x8$!sy&!#kB+QQ3k!s%$!x>$S3n!sr'f!s^%Q!sm&f!sm82!sm-!s`+g!s`1g!s`-g01?<S3o!se&!#]4%!vH&1SQ2I!sS$6!sQ%@GS3p!sQ$!sH$!sD'4!sD%APS3q!sA23!sA%BlS3r!wZNqf!sh+<g01DAS3s!sL$!v]&!uu&!uB&!sQ'5!zs/!}^DtQ2dfr!}^6qQ1UfofnO2S3tO2!sJ&!}^6t!}^Xq!}^1t!s:'!}^@v!}^S!y#$r!zi4!yp'!z_,q!y1/!s5&!yk/s!zZ1!zM-r!zM1r!s`6!zM:!s`0g!s`0o!s`&!zH7r!zH&Q!zC%s!z$+r!zC&Q3q!s<2!w,$!z9Ptfs!sc'<Q!z4-r!z4%!s,$!u%$!sL'!z41!ut+t!vV<s!vV1s!vV3t!vV<!s`0g!s`0o!s`&!vV7s!vV1t!v@+s!vV-!s<1!vVUuft!sc'!vV0s!vV%!s,$!u%$!sL'!vV-!}bDxQ2dfv!}b6uQ1UfsfrO2S3uO2!sJ&!}b6u!}bXu!}b1u!s:'!}b@z!}bXv!yF<u!yF1u!yF3w!yF<v!yF1v!yF3w!yF9v!yF1w!y0+v!yF-!s<1!yFUxfw!sc'!yF0v!yF%!s,$!u%$!sL'5!|t7x!ur<w!ur1w!ur3x!ur9w!ur1x!u\+w!ur-!s<1!urUyfx!sc'!ur0w!ur%!s,$!u%$!sL'5!|8L|Q2dfz!|86yQ1UfwfvO2S3vO2!sJ&!|86v!|8Xy!|81v!s:'!|8@~!|8Xz!xb<y!xb1y!xb3{!xb9z!xb1{!xL+z!xb-!s<1!xbU|f{!sc'!xb0z!xb%!s,$g!s,$!sL&5!{T0!u6$|!u69{!u61|!tx+{!u6-!s<1!u6U}f|!sc'!u60{!u6%!s,$g!s,$!sL&5!zpIp+01AQ2df~!zs6}Q1Uf{fzO2S3wO2!sJ&!zs6w!zsX}!zs1w!s:'!zs?p+01C!zvS!x+$~!x+9}!x+0p+01@!wq+~!x/,!s?5!x2T!w1$!sn$!si'!x80~!x8%!s,$g!s,$!sL&5!zF-!tr'A!tY'!sv$!tu1!sB4!txXB!y0&!sl+!t{/!s:&Q3f!s0+g!s0'!sX,5!z?KEQ2dp+01C!zB5!tY$Q1U!sz$f~O2S3xO2!sS,!zK6x!zKW!t6$!zN1x!s=-!zQCG!zQS!x7'C!ws/B!x71D!sB/C!x7[!s'$D!sl-!x73C!x7+C!x7+C!x7+C!x7+!tf+E!tf/D!tf[F!sq$!sl-!tf3D!tf+D!tf+D!tf+D!tf%!yuGI!yu&G!yu9F!yu&D!ue%2S3y!yx%!$+V;y!yx[!$+Y1y!s=-!yxC!$+_R!wq%G!wq/F!wq[!sd$H!sl&G!wq6G!wq+G!wq+G!wq+G!wq&!tHVJ!tM$!sn&H!tH6H!tH+H!tH+H!tH+HO1O5!y9GM!y9&K!y99J!y9&H!uE%2S3z!y9%!$/e;z!y9[!$/h1z!s=-!y9C!$/nR!wSSL!uh&I!t_'!#r'%ESS3{!sG$O1Q1G!s{&!s6+g01FjS3|g01H1S3}!t7A!t,&KO1O8!w`$!so%3!so%ICS3~!s8$Q3Up,1KO3Q1=g01JGS40!v/$A!uE%f0O1g01J`S41Q1@O1S42O3O1S43Q!sP++01Nf1O1Q!sB%!vX%i221x!v]$!vQ&!z12L!z1+L!z1+L!z1+L!z1KQ!z1&O!z19N!z1&!w;%O2S44!z1%!$3l:44!z1[!$3o044!s=-!z1C!$3uO!sL%f0Q!yD%N!yD2O!s6$Q3|Q!y:JN!y:'P!se%!#52$!y5$O!y5/Q!xa2Q!xa4!x\0!tb/P!tbSO!tb'Q!se%!tb-P!tb?R!tb>!z>2P!z>+P!z>+P!z>+P!z>KU!z>&S!z>9R!z>&!vz&2S45!z>%!$8$:45!z>[!$8'045!s=-!z>CW!z>W!xM,R!xMSR!xM'T!v%$!xM/S!xM?U!xM?!tPPS!tP'!wd$T!tP/T!tP?V!tP<!yu2T!yu+T!yu+T!yu+T!yuKY!yu&W!yu9V!yu&!vf&2S46!yu%!$;s:46!yu[!$;v046!s=-!yuC[!#55X!x;LU!x;'W!t`%!x;-W!x;?Y!x;=!sg+X!sg?Z!sg:!xz2X!xz+X!xz+X!xz+X!xzK]!xz&[!xz9Z!xz&X!un$O2S47!xz%!$>k:47!xz[!$>n047!s=-!xzC_!xzY!wR$Z!wR?]!wRI[!wR+[!wR+[!wR+[O1O5g01KB!$,nB!tA$p+01\fb!#CH&LGS48!s_/!sK%!{%'+01\O8!sQ%MRS49!#Qs%!sH%!sD$4!sD%N\S4:!s8%!#D%%P3S4;!sV-p!sV,!|7$!to'+01]!{f/!t&$g01Q<S4<!s?0!$h&+29!vo8_!#=v?!s$'Q1GQ!uk5^!uk/]!uk$Q!uf+^!uf']!u6%!ua%]!#9;$!u\+^!se,!u\7^!uC/!sx$Q!uW1^!uWD`!uWF!}NGb!}N&`!}N9_!}N&!yD%O2S4=!}N%`!}N;=!}N[_!}N1=!s=-!}NCd!#LdQ!xb5`!xb/_!xb2a!xb'`!xb/`!xb2a!se'`!xb8a!xN/a!xb6a!xbDc!xbG!u//b!u/'a!u//a!u/2b!u/'a!u/8b!ts/b!u/6b!u/Dd!u/D!ziGf!zi&d!zi9c!zi&ap!wJ$2S4>!zi%d!zi;>!zi[c!zi1>!s=-!ziCh!ziS!x:'d!x:'c!x:/d!x:2e!x:'d!x:8e!w~/e!x:6e!x:Dg!x:E!tl+e!tl2f!tl'e!tl8f!tX/f!tl6f!tlDh!tlB!y~Gj!y~&h!y~9g!y~&e!w,%2S4?!y~%h!y~;?!y~[g!y~1?!s=-!y~Cl!y~S:!t$&!ww0i!ww'h!ww8i!wc/i!ww6i!wwDk!wwC!t]/j!t]'i!t]8j!tI/j!t]6j!t]Dl!#Un@!yTFn!yT&l!yT9k!yT&i!vt%2S4@!yT%l!yT;@!yT[k!yT1@!s=-!yTB20!yTS!wh'l!wh'k!wh8m!wT/m!wh6m!whDo!#ZXB!tB3n!t-/n!tB6n!tBC!v,$!#Ti;!y&E22!y&%20!y&9o!y&&!t}$lO2S4A!y&$!sV&!y&6A!y&[o!y&1A!s=-!y&C4!#h%R!wM020!w9-21!wM521!wMD3!#Y8B!sn$2!t&62!t&D4!#SU<!xOF6!xO&4!xO823!xO%21!v#%2S4B!xO%4!xO;B!xOZ23!xO1B!s=-!xOC8!xOS!vy$4!w565!w5D7!#WdD26!slD8!#S=:!wyF:!wy&8!wy97!wy&5!uZ$O2S4C!wy%8!wy;C!wy[7!wy1C!s=-!wyC<!wyX8!vwD;!vw:!v'$Q!%JGB!v}$!#V'&RDS4D!sz$!#Ue&S[S4E!#8~$2;p!#U9$ThS4F!#FW%!sB+!$Lj,}!sB4!%@:-!sB4!$9T&24!sB5!uq-!sB4!$2<%g01UlS4G!xT&C!s%$c!%=b+f1O2S4HQ1cQ1r!%-$%4IQ2MO2S4J!%C?$f2O2S4Kg01W4S4L!t2&@f4f3O4!vr%S4M!v{+000i234len'!w1$3i242P!s2%4!vV%X@S4N!v:,!%Kj&EO2S4O!s6$!wD$O2S4PO!sZ&YPS4Q!wD,!uB-O!uB0R!z9$IQ2RO2S4SQ!th1!t`%!tZ/ZlS4T!wk5!{'$!s?'!y{2!s?-!%AJ'2LO3!vM%Q2QO2S4U!sK&<!to,Q2Q!{H'!{B5!s$'!~PG?!~P&=!~P9<!~P&:p+029O2S4V!~P%=!~P;V!~P[<!~P1V!s=-!~PCA!#BxR!}2$=!#IN%!{Q'>!#7[$!}$3>!}$>>!}$>>!}$>>!}$>>!%;T+!|{14HQ4JQ4KQ!|G+C!|G1W!z]>Q!|4+>Q4OQ!{s&Q!{n%>!{n/4RQ4SQ!ssBT!v85!{4->!{M;>!{M3!{B+?!{BS!vQ/?!x$9?!x$>?!x$>?!x$>?!x$>?!x$MD!x$1X!x$H?!x$5?!x$6X!x$E?!x$;?!x$;?!x$<@!x$P!#4BFC!#4B%A!#4B8@!#4B%>p!}{$2S4Y!#4B$A!#4B:Y!#4BZ@!#4B0Y!s=-!#4BBE!#4BR!y\'A!{39B!{3>B!{3>B!{3>B!{3>B!{3MG!{31Z!{3HB!{35B!{36Z!{3EB!{3;B!{3;B!{3<C!{3Q!vO/C!wg>C!wg>C!wg>C!wg>C!wgMH!wg1[!wgHC!wg5C!wg6[!wgEC!wg;C!wg;C!wg<D!wgN!#3rFG!#3r%E!#3r8D!#3r%Bp+02AO2S4\!#3r$E!#3r:\!#3rZD!#3r0\!s=-!#3rBI!#3rZE!zr>F!zr>F!zr>F!zr>F!zrMK!zr1]!zrHF!zr5F!zr6]!zrEF!zr;F!zr;F!zr<G!zrO!vM/G!wI>G!wI>G!wI>G!wIML!wI1^!wIHG!wI5G!wI6^!wIEG!wI;G!wI;G!wI<H!wIL!#3;FK!#3;%I!#3;8H!#3;%Fp+02EO2S4_!#3;$I!#3;:_!#3;ZH!#3;0_!s=-!#3;BM!#3;ZI!zT>J!zT>J!zT>J!zTMO!zT1`!zTHJ!zT5J!zT6`!zTEJ!zT;J!zT;J!zT<K!zTM!vK/K!w'>K!w'>K!w'MP!w'1a!w'HK!w'5K!w'6a!w'EK!w';K!w';K!w'<L!w'J!~WGO!~W&M!~W9L!~W&Jp+02IO2S4b!~W%M!~W;b!~W[L!~W1b!s=-!~WCQ!~W[M!z6>N!z6>N!z6MS!z61c!z6HN!z65N!z66c!z6EN!z6;N!z6;N!z6<O!z6K!vI/O!ve>O!veMT!ve1d!veHO!ve5O!ve6d!veEO!ve;O!ve;O!ve<P!veH!}sGS!}s&Q!}s9P!}s&!#;c$O2S4e!}s%Q!}s;e!}s[P!}s1e!s=-!}sCU!}s[Q!yp>R!ypMW!yp1f!ypHR!yp5R!yp6f!ypER!yp;R!yp;R!yp<S!ypI!vG/S!vGMX!vG1g!vGHS!vG5S!vG6g!vGES!vG;S!vG;S!vG<T!vGF!}7GW!}7&U!}79T!}7&Rp+0!#o_$h!}7%U!}7;h!}7[T!}71h!s=-!}7CY!}7[U!yRM[!yR1i!yRHV!yR5V!yR6i!yREV!yR;V!yR;V!yR<W!yRFg01\@p!$pAA!%fQCg01]\S4j!$Ui&2S4k!tp$!$:S%FO2S4l!s8%!uW02S4m!s=&!&=B/S4n!s='!#A,,2S4o!s='!v'-2S4p!s='!xU-2S4q!s:$!v=/2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4x!#3}%kQ4x!|gG\!|g&Z!|g9Y!|g&W!y&%2S4!$|w$!sV&!|g6!$|wZ2Y!|g1y!s=-!|gC^!|gS!v<$1GQ4lQ4w!vEG`!vE&^!vE9]!vE&[!v9$O2S4!$z'$!sV&!vE6!$z'Z2]!vE1z!s=-!vECb!vES!v<$1GQ4mQ4v!vEGd!vE&b!vE9a!vE&_!v9$O2S4{!vE%b!vE;{!vE[a!vE1{!s=-!vECf!vES!v<$1GQ4nQ4u!vEGh!vE&f!vE9e!vE&c!v9$O2S4|!vE%f!vE;|!vE[e!vE1|!s=-!vECj!vES!v<$1GQ4oQ4t!vEGl!vE&j!vE9i!vE&g!v9$O2S4}!vE%j!vE;}!vE[i!vE1}!s=-!vECn!vES!v<$1GQ4pQ4s!vEF30!vE&n!vE9m!vE&k!v9$O2S4~!vE%n!vE;~!vE[m!vE1~!s=-!vEB32!vES!v<$1GQ4qQ4r!vEG4!vE%32!vE831!vE&o!v9$O2S50!vE$!sV&!vE550!vEZ31!vE050!s=-!vEC6!vESqQ4rg01^!&+J_!%j_&!s%%nO1S51O1S52O1S53O1S54g01`DS55g01`oS56Q54!sV&54O1S57O1S58O!&R`$P!&N'$59!s1$8O1S5:O2S5;g01aGS5<g01alS5=Q1CQ56Q2GQ1eg01bKQ54Q59g01bmS5>!sE$9O2Q58Q5:Q!s7&!sq$?O<g01cGQ2JO1S5@Q!&-X$2KO2S5Ag01clS5!$$7,2yO2S5CQ!&W5%b!s7&D!s4'w!sQ1O2!wI+000S5EQ5!#~q-!sb$FQ27Q!sh06!sh>Gg01d]S5HQ1QQ1!z?$I!$<y%1QO2S5J!so&1n!vd&bQ1o!sl3K!sK'!sY$Lg01eES5Mg01eaS5N!t&%f1O3pB0000i252Ha!yF$5S5OQ5LQ5M!si'!t'/!sF$PQ!tl%2xO2S5QQ!ta+2x!ta+!uq%R!td1S!t#&!tO%2x!tO,!tI'T!sH'D!tA1U!tA&3WO2S5V!tA,3W!tA+3X!u|3W!t>03W!t>5X!ua0!sh0!sF$YQ5BQ1UQ2C!%lV&O2S5Z!uU&[!s^&5ZO2!xP0!sH&!t^3\Q5Bp,1S!se&]Q1q!s]/!sA-^!sa3_!tW':!tW/`!sU&a!tW'`!tW3`!tW8b!st&1w!st/c!st&d!st'c!st3!sH'e!sw3f!wf'ZO2S5g!wf-Z!wf,[!s\3h!wf1Z!wf5i!wf1[!wf3j!tF&1jO2S5k!tF,1j!|+,k!tF3l!tF01j!tF5m!{i1k!tF3n!x8%G!v-&o!sO%p,1G!vQ1!sJ+!tQ3p!wH'r!sI$!&3h$2nO1S5qO1S5rO2!wa/s!t7&t!wa's!wa3s!t58uQ3Eg01fES5vO1g01g1S5wQ!s3'QS5xQ1C!s3%oS5y!s3'hMS5zg01i1S5{!s;'i\S5|g01j;S5}Q5}g01j[S5~g01k;S60Q1Cg01kfS61!#78&S62g01lIS63Q!s<&:O2S64O4g01m0S65O7g01mPQ!t6&Q5~O2S66g01n2f0f2Q5>Q3Ag01ndS67O2S68Q1M!s9%oDf0f2O2Q67O3dg0200Q1CQ1bf1O3O4S69i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5;f0i297__arith!s<$9i2:7__sat28!s7$:i2;!s7&9!s7$;i2<!s7%30!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>i2?!s7&3!s7$?i2@!s7&4!s7$@i2A!s7&5!s7$Ai2B!s7&6!s7$Bi2C!s7&7!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7%4!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L4cstr!s4$LO4O>Q3~!#?[$g020OS6:!#\B$g020lg021HS6;!s9%O2Q54g021hp,!&yp,!#@70O6g0234S6<!#]2%1bQ1bO4O4S6=O3g023TS6>!sC&6=O3O3Q1=!#BJ%!#=Z&g0241S6?Q1<f0O2S6@!#3<$6@Q2CO2O2S6Ap+01Lf1f2f1f0O2O2i2M2HxpB012M!s+$2Q1=Q6A!$ZH-3!$_/1!sQ$1122g024[p+036!#B['+035p+01FO5g0261S6B!#_v$36Q2pQ58Q1a!sK$!%2f$273!uL$!s:$6O!|c$!sX+8!sX%f0O5i2N1z!tn$Nf0Q1b!#Im$6!sR,7!t+'b!s}%O!sj'!$[B$28WS6Cg029a!%&q-37!wO%1SO6S6DQ5!&q_&2jO1S6EO1S6F!s}$d!sT$O1p+01HQ5>Q1?Q!xR%5=O2S6G!wF$:iS6HQ6GQ6CQ51O3O2!sQ&!~k$6H!uU$D!sA&O<!ua/!&g-%6FO2S6I!tB0O5p+032!x]$!'%C$p+039!sD%!#H@$!'%D8!sM$O5Q!'%B,!s9%!&9Y$!sv1:!tV$!svD:!sv5:!u_$!#KtE>!#Kt%<!#Kt8;!#Kt$!uP%8O2S6J!#Kt$<!#Kt96J!#KtZ;!#Kt/6J!s=-!#KtB@!#KtQ!w%-<!vL&!w%B=!w%5=!'&B$!s]@>!s]5>O3!w^GB!w^&@!w^9?!w^&=!u:$O2S6K!w^%@!w^;K!w^[?!w^1K!s=-!w^CD!w^S!vh=@!vh5AO3f1!sZ?BO!uO$!~0+CQ1rQ4O!&N,+!#3T$LO1S6MO1S6NO2S6O!~G$rQ2w!&qm/!#?>$PQ2yO2Q2|O2S6Q!t-C36O1O1S6RO1O2S6SQ58Q6P!s\:2BO2S6T!tL/p,!&t5%`O1S6UO2S6V!tO/W!tOC12Q1hO1S6XO1S6!#ip$2S6ZQ58p,1S!se@5q!sU'[!sU$!&Wd%!sY=W!sT%\!v^96FO2!u2/]!u2F2u!v^%^!tX'_!v<4!w]%`!t$/a!t$D!'0]&2S6b!wZ$`!sY@6M!tU%cO2S6dQ58Q2}!u4G!&V-'S6eO2S6f!sa$p!t:AR!sW%gO2S6hQ58Q!#8}$!xTC]!t:,iO2S6j!vH,39!v</kO5!sq;2A!v4'l!tx$!x%&!&;-0!s$,!#4uF!$Q2%3!$Q283!$Q2%3Bp!~-$2S6m!#4u$!$Q2:6m!#4uZ!$Q206m!s=-!#4uB!$Q2R!v}+EQ!#3T$!#303FQ!~k:FQ!~`%!~94FQ!}l;FQ!}W?FQ!}G%!|~4FQ!|\%!|=4FQ!{{:FQ!{c:FQ!{A:FQ!{%:FQ!z_%!zL1FQ!z7J!sq/G!vi;G!vi;G!vi<G!vi@G!vi;G!vi;G!vi;G!vi;G!vi;G!vi;G!vi8G!viH!}xG!$Oo%3!$Oo83!$Oo%3Fp+03EO2S6n!}x%!$Oo:6n!}x[!$Oo06n!s=-!}xCM!}x[I!yt;J!yt;J!yt<J!yt@J!yt;J!yt;J!yt;J!yt;J!yt;J!yt;J!yt8J!ytI!so/K!vN;K!vN<K!vN@K!vN;K!vN;K!vN;K!vN;K!vN;K!vN;K!vN8K!vNF!}BG!$NZ%3!$NZ83!$NZ%3Jp+03IO2S6o!}B%!$NZ:6o!}B[!$NZ06o!s=-!}BCQ!}B[M!yY;N!yY<N!yY@N!yY;N!yY;N!yY;N!yY;N!yY;N!yY;N!yY8N!yYG!sm/O!v3<O!v3@O!v3;O!v3;O!v3;O!v3;O!v3;O!v3;O!v38O!v3D!|dG!$MK%3!$MK83!$MK%3!#9?$O2S6p!|d%!$MK:6p!|d[!$MK06p!s=-!|dCU!|d[Q!y><R!y>@R!y>;R!y>;R!y>;R!y>;R!y>;R!y>;R!y>8R!y>E!sk/S!uo@S!uo;S!uo;S!uo;S!uo;S!uo;S!uo;S!uo8S!uoB!|,G!$LA%3!$LA83!$LA%3Rp+03QO2S6q!|,%!$LA:6q!|,[!$LA06q!s=-!|,CY!|,[U!xz@V!xz;V!xz;V!xz;V!xz;V!xz;V!xz;V!xz8V!xzC!si/W!uO;W!uO;W!uO;W!uO;W!uO;W!uO;W!uO8W!uO@!{IG[!{I&Y!{I9X!{I&Vp+03UO2S6r!{I%Y!{I;r!{I[X!{I1r!s=-!{IC]!{I[Y!xZ;Z!xZ;Z!xZ;Z!xZ;Z!xZ;Z!xZ;Z!xZ8Z!xZA!sg/[!u4;[!u4;[!u4;[!u4;[!u4;[!u48[!u4>!zfG_!zf&]!zf9\!zf&Zp+03YO2S6s!zf%]!zf;s!zf[\!zf1s!s=-!zfCa!zf[]!x?;^!x?;^!x?;^!x?;^!x?;^!x?8^!x??!se/_!tq;_!tq;_!tq;_!tq;_!tq8_!tq<!z0Gc!z0&a!z09`!z0&^p+03]O2S6t!z0%a!z0;t!z0[`!z01t!s=-!z0Ce!z0[a!w|;b!w|;b!w|;b!w|;b!w|8b!w|=!sc/c!tV;c!tV;c!tV;c!tV8c!tV:!yRGg!yR&e!yR9d!yR&b!w0$O2S6u!yR%e!yR;u!yR[d!yR1u!s=-!yRCi!yR[e!wa;f!wa;f!wa;f!wa8f!wa;!sa/g!t;;g!t;;g!t;8g!t;8!xtGk!xt&i!xt9h!xt&!s3$eO2S6v!xt%!'H$:6v!xt[!'H'06v!s=-!xtCm!xt[i!wF;j!wF;j!wF8j!wF9!s_/k!sx;k!sx8k!sx6!x>Go!x>&m!x>9l!x>&j!ut$O2S6w!x>%!'F2:6w!x>[!'F506w!s=-!x>B41!x>[m!w';n!w'8n!w'6f]!$-G2o!u;%!s\'40!#}+0`O1S6xO1S6yO2S6z!tN$3!t5-!sW+!$6`${!tV$VO!&M6F4!$\\%4!$\\84!$\\%3o!uD$O2S6!$fa$4!$\\:6!$faZ41!x=1|!s=-!x=C6!x=Z42Q!vm73Q!vb,!{:&!$Cm,+044!ww25Q1rQ1YQ5rO2S6}Q!$&Y+3!$M-$6~!$&\$70!yM1!s`+!$'R/1!$\Z$71!$'Z&O2S72!s|%!$21&1;O1S73O2S74!szA!sO$5!sk%6!ti,74!ti%77!ti&8!uy/!sj-6^O1S79O2S7:!se,6I!se&;!se&<!#8aK49!z2&7!z296!z2%44!wR$O2S7!&Ir$!sV&!z257!&IrZ46!z207=!s=-!z2C;!z2[7Q!y8%!xz48Q!xS%!x?48Q!x#%!wi18Q!wV%!w@+!sY/9!sr;9!sr89!sr0!x2G=!x2&;!x29:!x2&8!uh$O2S7!&G;$!sV&!x26!&G;Z4:!x21>!s=-!x2C?!x2[;!v};<!v}8<!v}1!sW/=!sW8=!sW-!wTGA!wT&?!wT9>!wT&<!u2$O2S7!&Di$!sV&!wT6!&DiZ4>!wT1?!s=-!wTCC!wT[?!vb8@!vb-p!|>$!+O81!vW$!ur%!s[+B!#766_O1S7@O1S7AO1S7BO1S7CO2S7DQ58Q6I!tD/!sg-6LO1S7EO2S7F!#67&!#>F%Q6NO2S7G!xLIF!xL&D!xL9C!xL&A!ul$O2S7H!xL%D!xL;H!xL[C!xL1H!s=-!xLCH!xL[DQ!w-7EQ!vs%7GO5g02;G!tY&EO!#@A%4C!wU$O2S7IO2g02;iS7!&02$!sO+7IO2!u?$I!s;,!sR$<MS7K!sO2O3Q!s:+F!t4+D!uv%2S7LO2Q3AQ!t2/G!sM+E!sR$O2S7M!tA&M!sJ,!#6pH!'+V%4!'+V33AQ1=f2!+FN3!'t;4!'rs&2bO1S7NO1O1S7O!#?L'!s$+S7P!+<C$7Q!s|71Q!'u?82Q6xO1S7RO1S7SO1S7T!st%U!t/5V!t/&Wn010!s#$20000!uW,!zu5!vh%H!vS%2S7X!{+[!'-f07X!s=-!{+C!'-fP1!xy,H!xy+F!x~$O2S7Y!z&%jS7Zg02=KS7[g02>SS7\!{L&Jg02?YS7!s3$Lg02@]S7^Q1CQ3CQ1Cp,1S!s0%Q1Y!s9'!#tW$!s=&!#3w'!sC%+04G!s1,F!sb'!tp$IO1Q3EQ!'=D$!s$/g02A:S7_!s0$BAS7`g02CDS7aO4S7bO3S7cg02DHS7dg02EPS7e!$|x0!s%a58O1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7!zr$yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80Q6cQ58g02FXS81g02G`S82Q81Q7eQ!sO$83g02HhS84Q2oO1O2S85!$yx$86Q84Q2|O1S87O2S88O4S89Q3CQ7[Q7dQ86Q2|!uc$lO1Q84!+G@$4S8:!sJ%g02J0S8;Q67g02K8!sI'!sQ/<!su-0Q6eQ58Q85O4S8=!s@-3Q2o!s@$!s_,>!s_038!sE$1Q83Q84Q6U!u@%?O4S8@!t11y!sP032!sP%AO4S8B!sP&!td+!tm279!sb'2!t:-F!sh%C!vT&DQ!vL%EO4S8F!sf-D!vL:G!tn1g!t2&!zK+!x9%HO1S8I!s`%38!tA%JO4S8K!tz:C!sn$CO4S8L!vi0!$gm$!{R/8IO1S8MO1S8NO1S8OO1S8PO4S8Q!t''!x3'jS8RQ8Pg02L\Q73g02MdQ7eQ!sd%S!s1$!sj$TO2S8UO2S8VO4S8WQ3EQ7[O1O3S8XO3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^O3S8_O3S8`O3S8aO3S8bO3S8cO3S8dO3S8eO3S8fg02NlS8g!#3{&!#@Q%6cO2S8hQ58Q2}Q2}fTg02P:S8iQ1CQ2}Q1CQ1!'vM$}f0O3pB012N!%-\%2}O2g02PXS8j!sR$!+0]${Q5:Q2G!~2%8kO2S8lO2S8m!sT$Q8S8nQ2}Q8mg02Q[S8oQ2pQ5:O2!$n{&CQ5:Q1!u=$pO1S8q!tQ'p!u+$!t-%w!s\'S8rO2Q8j!s6,s!#7e+g02R<S8t!t1+!$|}$!sN%u!#8l%1bQ8s!sB%8s!sB$O2!se,cS8v!se/!tj%2S8w!se$!s7$!se%cQ8s!sB$!se-SJS8x!se+8p!uA&8r!uW$!sM+T0S8y!sM6sQ2p!sM'!s[$!s:$1CQ55!u3,1rf1!#TP$8zO2S8{!u@$zQ8mO2S8!s>$}Q1GQ!s?+!wo/!v%%~O2S90O2S91O2S92g02TVS93Q8{Q8|Q8{Q91g02U?S94!s:${Q5>p-0Q8{O2O3Q5!$uY'eQ1Cf!%$R$!w4%!$v`%UeQ1e!$tm%1i2O1y!sJ$O!sP%S95!u$$z!yq&8zO2Q8mQ90g02VCS96!t-'!s%/f!t:0!s19f!sS&!s~$g02ViS97!td+WLS98Q1f!tg&4O2i2P1m!sc$Pi2Q1n!s1$Q!vN$Q!tk&1QO2Q8lQ8~Q!tf9{!tfF{!tf/Q!ta'Q98Q1{!t\,!tW%!tR&!wt$Q5?Q8kQ5:g02X0Q!%9N$!s%%2GQ2G!t>:5=!}k'Gf0O1!t$&!%9d'?O<OBOBS99O<O6S9:Q5@Q5AQ5IQ5KQ5OQ5PQ5VQ5WQ5XQ5YQ5gQ5hQ5iQ5jQ5kQ5lQ5mQ5n!%/0%!ye%;!%/0+8~!}1+!y|%<!#B<'000S9=!%/3/8~!%/339>!%/3/90O!%/309?p-0!wN33CQ5vg02XUS9@g02YAS9A!xf%YjS9B!wE$4O2S9CQ!s?$Q!s:&3O2S9D!s:12O2S9Eg02ZS!si%[!{Y$!}f$!sI%3lO2S9FO3S9G!#B4'[eS9HO2S9I!t]%Q9@!s~17O2S9JQ!tg'\QS9K!s1%]:!s-&[!%0Q&9LQ9DO3!sg1!s?$MQ!tB'Q!t=%N!t='!s/+IQ3EQ5v!#D$+S9OQ!%0V'2^9S9P!s}$!s+-!%0h%f5!s63g02^WS9QQ1Cf5O2S9RO4O4f2!sd'!s?$!vy$Sf5!s]'!sI$1!t/0!sO%!w6$T!sO/!s[1S9UQ!%26'2_5S9V!%0y+|Q5}!s%$~Q!s=:5z!s=86!yG$!%20$1bO2S9WQ63Q64O4Q65O7Q41Q5}!tA%YS9X!t&U9Wg02`=S9Yg02`dS9ZQ1CQ2?O2S9[!t4'!shA[!ta0O7O8S9\!th'Q!u~Pg02aGS9]!vBV4g02akS9^Q9W!tY'6S9_!tW+!se?g02bRS9`!uF$!ux$1VO2S9a!wB&2oO2S9bO3S9cQ9^Q!sP$g02c5S9d!tM%!s^'!y?$eO3Q9[O3S9f!tZ'8!v0Bg02cXS9g!vL9!xHXQ9YQ9a!tO&S9h!sVB!ut%!ui'1vO2S9iO3S9jQ9Y!v#'|O2S9k!xZ+!thX!t/&!#]r-!s%G1!s%R!sh475!#UQ,9lO1S9!+pfS!s$3S9nO2S9o!w20!w/BjQ!||$d<S9p!v--QO2S9qQ10Q3VO1O3S9r!|b,7!|_D!y9Wo!tX&_S9s!{b-_O2S9t!s4'2!#8&'uO3!t`&g02eBS9v!t'7f!}/$w!u%E!zMG`!v?-XO2S9x!s4&6NO2O3!yb,!x>%y!s;$9YQ9u!{^+z!tV,!|U]!t\%eQ9kO3S9{!t'+|!sdB{Q63Q!xU%9qQ1<O3S9}!#6%,O8O8S9~O8O8Q66Q6!%>}$!%?^$!%?S$8i2R4__x1pB012Ri2S4__x!#AS$Si2T4__x!#Lc$Ti2U4__x4!s4$Ui2V4__x5!s4$Vi2W4__p!sl%W!#?q5!#K2,f5O2S:0Q1ef5!#K3/S:1Q8pg02efS:!s:+!+Ee&1rf5Q2oO2!#Lr'f2O2f6O2S:4!#Jh,fCS:5Q1GQ:0!t>$rf5!#3u$:6Q2|O!#sK%1cQ9nf5!#K|$:6Q3X!#]m$!sB+Q1Uf5f4O2O2f8O!,29'rQ1X!y4$Q9yO2S:7!uD%8!#KS/5!#4x$:9!#C{$:9!#K7%73O2S:!uh-!#D3/:;!s;212R!s+$S!s+$T!s+$U!s+$V!s+$Wf0Q3Yf<!#}M+,1Kf=fAfBp+01op+03hp,3HKWO;S:<!x_$9i2X8__sat20!x}%Xi2Y!s8&1!%D}$Yi2Z!s8'!%D~$Zi2[!s8'!%E#$[i2\!s8'!%E$$\i2]!s8'!%E%$]i2^!s8'!%E&$^i2_!s8'!zE%_i2`!s8'!zQ%`i2a!s8'!%G#$a!%EX&!s-$0i2b1q!s1$bi2c2H!tM%ci2d2H!tk%di2e2H!u1%ei2f2H!uO%fi2g1H!s1$gO3O6O8Q2[Q5w!'hO$:=Q:=!#d|&?Q:=O1S:>g02f]S:?!#V7%KQ1!,'4$2g]S:@Q!#c=$MQ!#c8aHQ!#cC2!#f/+!#c88Q7_O3Q7`Q7aO4S:AQ80O2S:BQ6cO2O1Q58O4g02haS:CQ:=f!sD$DO!,?O'2iCS:Ef0O1Q:@Q:AQ88O2O3O2i2h2bs!~$$hO2eQ!#f#+Q7bQ89O4eS:FQ7ZQ7[Q7cQ8:Q8eg02j@S:G!sQ'!$'I$vQ2pp+029!#Md&BQ2p!$&2$:!&x0$bQ2pO2S:I!%Rg,z!|,1S:JQ5CQ5EQ5FQ5GQ5QQ5SQ5TQ5U!#N]<[Q5\Q5]Q!%Yj$!$+6&:!%_9&74!%T%-77!t@3LQ5aQ!%YX$!$+3&:!#N:&6IO2S:N!se-;!se3OQ5dQ5f!#P4<oQ5pQ5tQ5uQ5B!$/h':P!sx&33O2S:Q!t1,6~!t13R!#6c%!#LB%!#L7&!#Jo%1O2S:S!#JR&!#=lo!#:P$e!#:B&:TQ!#=?93O6S:UO7S:V!#;j':T!#:$<!#9x$!#98$S:!#9;'!#9+&!z~$X!uP%Y!s:&!s3$Z!#6/3WS:[f0Q1xp,1S!|S%!#3&$!#5G%!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ai2i!#4E&!sn%ii2j!s8&2!#3f$ji2k!s8'!#4+$ki2l!s8'!#4J$li2m!s8'!td%mi2n!s8'!#59$ni2o!s8'!#67$oi2p!s8'!vT%pi2q!s8'!v`%qi2r!s8'!#67$ri2s!s8'!u&%si2t!s8&!%X4%!%Y'$LS:\!}[&:HQ!}$b:KQ!|P+:MQ!{uP:PQ:R!{<4!#Rj%!{7+!zaC63Q9i!#GV&!z-:!%b8&vO2f!v%%!y5`!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%]Q$!#:e$!%YX$s!s+$!wU+]!wU=!%d\$PQ6YO1S:^O2!#\W+!s4$!uO&fQ1Q!s7$S:_!#3E0!#\\/:^!#\\2!#\Y/!sb0!sC$!x|~!x|8p-0!#5C9!#59E!#RQO:U!#JUGeQ9iO3S:`Q9YQ!#QfE!#5w94O6S:a!t@A!t2&!#Nj7!s_G!#J:'0!yD$!#My'!#7,Hi2u4__p!#J,$u!wN,:5Q1Gf1!#G;$f0!#H-%b!#H-+f!#G~$b!#G~,!sQ$1!sQ$!yj3!#7\%!s+$uf0Q1cQ9np,1SO2Q1q!#7k%26!#D-%!}\~!}\Mi2v!#6E&!#87$vi2w!s8'!#87$w!s+$LS:c!#6W~!#6WQ!|SB!#>OVe!#Qy0bO3S:d!#>]'e!zeBdQ63Q:`!|R,!zU@!#>P'f0!z8%2oO2S:fO2S:gQ1eQ:fQ:!#t/&12Rf0!y]$!wi%!#8,~!#8,QO:Q2[Q!#K7-:>Q!#K&2!#Hf&6!%Pf%O!+h-'O4Q!#IA+Q!#I<0!#~j%2O3S:h!#oM%!#I>6:O4eS:i!#I>,<Q8d!#r@&bO2S:j!t/'@!sX$!t$'S:kQ:kO3!sy4<!sy$l!sy-=Q8cQ!#|c4eO2S:mQ58Q2pQ2pfPQ!#|^%p!tK$!#{3%!#|^-!|O~!|Oo!{RC9^Q!|&+!{PF!wD%fQ:fO3!{7~!{7f!$#f%8mO2Q8n!s1%!#}:%:IQ1e!sC'S:n!#Y[$!s<+90O2S:oO2Q93Q:IQ:n!s+$oQ94!s/$I!#|W%:I!#|WA95!yd%!#x6&p!#|0&Q!#w{$!y[~!y[G9;Q9=Q9>Q9?!#78N!#NxO:T!#>SR1mO1O3S:p!#7W'qO7S:r!#c\e!{O,!#8PE!#c=/!#8RG:X!#?I%1oO2S:sO2S:t!$+B2!sA$uO2S:vQ1eQ:uQ!#_e1!|a+p+04LO2S:!#=M$!|i~!|iRv!s+$!#?3%O4!#]M+!#94CBQ6e!#[Q'!#9#<5!#[=$!#8w;=O4eS:x!#7|,>Q8b!#7|-!%yy&!%z?$1C!#7t%1b!#4s+1b!#7t~!#7t[!#Pvb!#x_-!#Pv<!ux&Q1bO3!#Py~!#PyXQ8jQ1b!#7a'!s1$!$5u0bO2S:y!#Pe%!#7l$z!#7l%yQ9<!#7a%yQ:z!s7%Q94!s5$y!#7a&y!#7aD!t6$Q:j!#7Y~!#7Yj!yLC!#_>]W!#62G!#X0%}!#G\C!wj&!x$%::O2S:{!#X=~!#X=Y!#5:\!#4q$3O2S:|Q2o!#5E1!#G#?>O4eS:}!#5-,@Q8a!#F+438O2S:~Q58Q6VQ6VfF!#56%6V!#56+6V!#F+~!#F+~!#F+:!#O8'!#{X%UO2O3S;0Q9^Q;0!#FBQ1rf0!si$S;1Q;1!#FL~!#FLj6V!#5i'!s1$!#5i/6VO2S;!&8u$!sN%S;!&-$%!s<+90O2S;4!#5t$;2Q;!s+%4Q94!s/$2!#5t%;2!#5tD!z7$!#FW%6V!#FW~!#FW~!#FWE!#EPg!z],!sS@;0!#EPU!#E:3!{<%5!#eM$;5!#E75Q!#E&~!#E&~!#E&738!#E&E?!#E&A@O4eS;6!#6z,BQ8`!#V$5yO2S;7Q58Q33Q33fG!#6z%33!#3c+33!#6z~!#6z~!#6zI32!#6z$8Q9^Q;8!#6zV32O2S;9Q;9!#6z~!#6zj33!#6z'!s1$!#VH&QQ1e!sC'S;:!#EZ%!s<'!#6o$;!#Ee%QQ;:!s+$;Q94Q:QQ:Q!#Ee&Q!#6oD!z+$!#6o%33!#6o~!#6o~!#6o~!#6o/8!#6oH8!#6of!{1%<!#6o%<!#6o~!#6o~!#6oK6y!#6oEA!#6oABO4eS;=!#fl0_Q!#f'/<Q8^!s81FQ8]!#7;-!$~k&Q7<f9!#70%7<!#3q+7<!$cj37<!$b;$7<!~1+!s1$Q8oQ6I!$`=%!$c#&6I!$c#/!sF&S;>!sj%!s6+?!$c#+Q8t!sn,!$bo,;?!y7&?!$>b/Q8v!sU,!$b_,!sU%cQ;?!$b_/Q8x!sU,!$b3&;>!$bZ,Q8y!sH6?Q6I!sH+;>!s:&!$bU$8}Q92Q!$[h[!~\-!$A^5!$W9+Q!$UJ+!#a|;!$RgYQ!$QoI!$Nt26FO2S;@O3S;AQ9^Q!$Q67!$ED?!~u%!s+$S!s+$T!s+$U!s+$V!s+$!$Dl6:1Q!$D606FO2Q!$C}+Q!$ArTQ!$AF&!s+$!#3j^!$?~'!s+$b!s+$c!s+$d!s+$e!s+$!&cC$g!#3@O79!#3@EE!#3@AFO4eS;B!~t-GQ8\Q!$=A46I!$=A$:\Q:]Q!#{<~!#{<~!#{<X!{;%C!#jc&;D!#;OAC!#{<`!|W%EO2S;FQ1eQ;E!#{<~!#{<~!#{<<D!#{<;!#Zt?G!zm$G!zm-KQ8[!#Jx5gO2S;HQ58Q39Q39fL!#Jx&9Q!#Jx+9!#Jx~!#Jx~!#JxJ8O2S;IO3S;JQ9^Q;J!#J{W!sl$KQ;K!#J{+!%T=+!#K$~!#K$\9!#K$+9!#Z|239O2S;LQ1e!sN'S;M!#Z|%!s<'!#K3$N!#Z|%LQ;M!s+$NQ94!s/$L!#Z|&L!#K3E9Q39!#K3&9!#zU~!#zU~!#zU|!zs22B!$_-&!#zU+;O!$``-!#L7\J!#L7HJ!#zR^!$4#$BO!-dc$S;PO2!#LQ2!|_$Q!#F@%Q!#zS7!|o+p+048O!$9&$!#L`~!#L`~!#L`1g!#@FEJ!#@FAKO4eS;R!#LN0Z!#LN0LQ8Y!#LN/!%G'%Q6If5!#lT&I!#5D+6I!#8^~!#8^~!#8^:;CQ9^Q!#@H'!#8EJ;EQ;E!#l4~!#l4kI!#l4+I!#\8,NQ1e!sC'S;S!#\8%!s<'!#8'$T!#\8%NQ;S!s+$TQ94Q:NQ:N!#\8&N!#l%EIQ6I!#l%&I!#\8~!#\8~!#\8~!#\8/!#Gj+U!#GjF!#l+cFO2S;VO2S;WQ1eQ;V!#\>~!#\>~!#\>K7C!#6\EC!#6\ALO4eS;X!#6J,QQ8X!#6J-!'&k,4IO1!s0,p+01B!$2A&!sE,!#E$'!$i,&!#HI~!#HI~!#HI;eQ9^!$d$+!#6iIf0!u~%!#>3%!v<%a!#G}~!#G}^!x>,!$2m'!s8-!$2t0!s?'O2S;YQ!%Ts'!sc'S;!-yu%!sC3!#7C$[!#HH%YQ;Z!s+$[Q94!s/$Y!#HH&Y!$3<E!z]5!$L0&!tm,!#H]~!#H]~!#H]{e!$~u00Q1iO1O3S;\!#7c']!#H]D!t5J!#H3Wef0Q1kO2S;^!#=q%ZQ1ef1!#Gp8!xZ%c!#Gq$V!#Gq~!#Gq~!#Gq5|Q6F!#8;EP!#8;AQO4eS;_!#8;,!%S$'!#7n&Up+04Gp+04FO2S;`!}#'!#7s,2!#7s~!#7sZ!s%%!|I3!%AR-2O2S;af1Q9TO4S;b!|cC!{:G!%4=$u!%42&!/&C%2S;c!$e7'S;d!|O+;d!#j0N!uM,!{m%Uf1!u;%eO2!{k%1Uf2f3!{o3!#if-f0p+04^p+0!+HZ&4aO1fH!$dq~!$dqR!s+$LQ8jQ;`!$@&$;fQ8n!s4%!y|~!y|&H!%0`';!'WQ,73O2Q:{!#md-S;!'WI073!%Mt3;!'WI0::!w`05S;j!{<M!$k+$!%NL:!%Lm,M!%L5/3nO2S;kQ9F!%L3'!{}'O3!|#2!{u%!%Ks39Rf3!%J`8S;l!%L14Q9SO4O4O4S;m!#:HY!#JoE!|q%71O2!|g+nQ9wO7S;o!%?\w!tD-1h!tD-p!$q}:8O6S;qO7S;r!t_~t!tW+s!tW;9O6S;tO7S;u!tWC;]!ty~u!#_jG9uQ!%+w/;v!#a8g!#7B%eQ9uO3S;w!#aFHw!#@91S;x!%A4$!#zkcB012ui2x4__p!#L}$x!~@<!#H&&f4O2S;yf5O2S;zQ1GQ;yf7O2S;{!s3&9O2S;|Q1ef3Q1k!#AY%0Q1c!%?Z$S;}O2S;~!#H|,Uf5f6O2S<0!#bt$<0Q!%?0:!#|9R!s+$u!s+$xf0Q1xQ2;Q2D!%:D+!'oR&!$_N&`p+04ap!&4i&<p+04Lp+04Tp+04UO=!v~$!#CG~!#CG^3O6Q1e!$o{&PO2S<1!s4'VO2S<2!#Ba5WO4eg02kUS<3!#Bc$O2S<4O6!s$Ag02l6S<5!sr/!%p3%9Q8fO3O4S<6eQ<6g02m=S<7!t'$!tJ'KQ:AO3S<8!s['W!s/'!%pz'!%qe&!%t5+!%rB'!%s2&!%s_'!%tY4!%tt+!%uO&!%v&'!%vR'!sS,:!u2,!%qW'!s$?S<9O3S<:f0O4Q!u{+KQ:AQ<:O4S<;eQ<;g02nKS<<Q1MQ1=!&#j%N!/@M&QQ1RO3O2S<=Q!/Z[$G!sO22hO2S<>Q1!z<$IO1O3S<?!sN5!sw&`!sw+@!sY&H!sY%AQ5MO2S<!,D,$4BQ<<Q<?Q<Bp+04A!s4$AQ5Mp+04@Q1R!#<&$!t5,<=Q1TQ!%D@'N!%D@bIQ!%DK2!#D7%K!%D@H<CQ80O2!&+3'!ts%>!ts&<CQ8S!sD4@!sD-T!sD&5M!%+0$S<DeQ<Deg02nfQ<!tg$NQ3C!'aE$g02onS<EO2S<FQ!'fO$<EQ1QQ80O4Q3CQ!s=0^Q8S!s=6`Q8TO4Q3EQ<F!uT'S<GO3S<HeS<IQ<HQ<!/&V$qQ!,^b%!%[0S!s%~!s%0!%[EHS<J!sKE!s$AS<KO1S<LO2S<!{$$!/Vs$!#91'YO2S<OQ1eQ1YQ!sM%PO2S<Q!sM&3R!vj$!zN&59O2S<RO2S<S!sG&2>Q1e!za,!si%TO2S<U!t8/p+04JO2S<VQ1e!s3$Q1PQ<JO1S<WO2S<XO2S<Y!sY3IO2S<Z!sY&IQ!sQ%[O2S<\!u>1!{d$LO1O2S<]!#R<+LO1!s[&^O2S<_!}}&`O2S<aO2S<bO2S<cO2S<dO2S<e!yY$qQ<M!#Ri~!#RiQ:WQ!%F21MO!%F2e!s+$!#ORl!vN~!vNQ!%>N\!#^J9UQ:qO7S<f!$AOIeQ!'{S'!{u%g!#G-&<h!%<JH!%LN'f1Q:sO2S<i!#Ut$!sv%j!#CF3Wf0!%;T+!y5~!y5\O4S<kQ<<Q<QQ<d!s/$OQ<P!yL~!yLU!#TLK!%{D0!$:`&2S<lQ9FO3S<m!#TT3S<n!zH+!#SYyoQ9YQ!#M'+9wO7S<!#SNZ;nQ;!{[$p!sg[pQ;tO7S<q!sg[!#Rj;:O6S<rO7S<s!t&Dz!}jJ!#Pn1xO3S<!#TE&!#P<n!#P4$i2y4__p!%jM$y!z9?!#;$$!%hA$0f!y{$uO2f5O2S<vQ1GQ:0f7O2S<w!s3&9O2S<x!s3&;O2S<yQ:8!#P8,!%o4$<z!#P+r!s+$y!#P2-3Y!#P59!/x+&p+040p+049p+04=p+04M!%hb%>!vw$!#:~~!#:~~!#:~~!#:~v!#{bC!$<},O7S<{!|dI<tQ63Q!#;E'!#;BT!$M+$!/u'$<|Q1eQ1Uf1!{$&}Q<L!#jD5Wf0Q1l!yv+Q!#;R~!#;R\~Q<<Q<SQ<cQ<<Q3RQ<R!#EH~!#EHY3T!'}j'+041!#EL~!#EL~!#EL~!#EL}!}LF!$OP%S!#iB'!%[IJ!#E{%2!}Qa!tG$!#tg%59!}C:3R!y[~!y[gO4S=0!}F$UQ<bQ<<Q2>Q<T!}F~!}F[!#eO,p+049!}G~!}G~!}G~!}G~:UQ!$Q?/!#O2V;PO2Q!#N}9!,js,!xJ~!xJ_O4S=1!|6$YQ<a!s/$VQ<X!#O&~!#O&\!#Gu9!#O67!&J@%Q;kQ<mO3S=2!#|TB!s+6QQ1Cf6O2S=3f7!#|Y,!s21;a!&Hu4!sf-7O2S=4f4!sf<!#}>03Q9RO4S=5O4O4!$-{`!#{[$[O2S=6!$/-,e!s@'gO2S=7!$/%'!#yYv!&B<+!$0@$=8!#}E,9O2S=9!#Y?&=:Q;t!tT\;nQ<r!sd]!#~l;;O6S=;!t#]!#RP;<O6S=<!&B%yWQ9YQ=7!vy+=!tT;=O6!tQ~Q=6!tQ+>!tQ;>!tQ0:T!#TI+!#TM\i2z4__x6!s4$zi2{4__x7!s4${!#7i%B!#Ti+!s+$yi2|4__p!&@0$|i2}4__p!sh%}!#44J!$7U&0f!&>\-!{e&f6!&>Z&!#~v&8O2S=?!0MU$!s:'7O2S=@f!/qL%=@f>!s0+@!s0+BO2Q=@!#UCC!#UONz!s+${!#:Z$!s+$!#U[/!s+$|!s+$}f0!#kT+dO1!$C@$=AQ1cp!#~g&bO2S=B!#V6,\!#V6,!/sV'!$#O2a!s{,!sk$fK!'A^&!#VM/+04Vp+04WOD!x{$!#<>~!#<>Q!tt$O4Q<<Q<\Q<`!s/$ZQ<[!#EP~!#EPY=B!wu+V!#@$~!#@$XS=C!#gp~!#gpl!#?c5CQ!#?UJ!#>4&6!#?+<=3!#>z/6!s20=5O4S=D!#>ha!#>]-=7Q9e!#>RK!#grD!#gSD!#fqD!u3A7Q63Q!$R&+=E!#:nY=>Q!#>$/!#rpLW!$>v+=F!#:\d!#:T$!#:F:!#9|B!$JP'0!#9y-b!#FF$G!#9V$HQ1GQ=Gf9O2S=I!s3&;O2S=JQ1ef6!$9['=G!#9v$ef6!u]$!#9co!#h:8=A!$9IEb!#8x0afK!#8s5U!#8s$@!w:$!#N3~!#N3SQ<<Q<_Q5M!s/$]Q<^!#8n~!#8nZA!w'1W!#WA~!#WA~!#WA~!#WA~!$_{-=F!#WAU^!#`W&!}q0!#jt/!$09,!'l%$!xa~!xahO4Q1RO4S=K!$<@$!$<F,!#5@%g0316S=L!$<H%O!$<HbJ!$<S3!$3P,!$<HE=MQ7}O2S=N!$HY$=NQ<L!#7B'!$4]&=LQ=MQ7~O2S=O!sO&O!sO=8HO2S=P!sO&PQ59!sO;IO2S=!%,r%=Q!sx>MO2S=R!sO&R!#:t$!sO8NO2S=S!sO&S!sO>OO2S=T!sO&T!sO'!$>`&!s$'S=UeQ=Ueg032:Q=M!$>c%5=Q1CO2S=VQ6<!''>%7}Q<LO4S=WQ3CQ!s@0~!s@&X!s@38HQ59O4S=Y!s@4I!sZ&Z!s@4MQ<WO4S=[!s@4N!s@&\!s@4O!s@&]Q3EQ=VO1S=^!y-1S=_O2S=`eQ=`Q1RQ5MeQ5Meg033C!zl&P!zlcK!zw4!zl&M!zlHQ=^O2S=aeS=bQ=aQ<<g034LS=c!$H]%O!tw&Q!twcL!u&4!tw&N!|eJdQ6<g035TS=eQ3Ag036ZS=f!'BQ%6iO3S=gQ3HO4S=hO4S=iQ1GQ!u?-!sh$Q!sc$Q=f!'Da%1PQ11Q!0h?%=jO3S=k!sk&lO4S=m!skB3Q6FQ7EO3S=n!s^&oO4S=p!s^BDQ2|Q!t>%q!s^&rO4S=s!$@-$=tO2S=uO2Q<<!|s&:~O!&m~'YQ6iO2Q::O2!#ML~!#MLl!$5RO!$4aD!#KN~!#KN+!$3AQ`!u_$tQ;IO3S=v!$3A{!#J6D<vQ<wQ<xQ!$2X/rQ<z!%r>$!$2V~!$2VL!'iC$p+04?!|2$!$2V~!$2V~!$2Vc;gQ;hQ;iQ!$m_QQ!#EXW!$1qJ!{6+!%`l%i!%He&!$dw+!#EyN<|!#4k%<}!#4k+!#E{8!$1q+U!#Eg~!#EgW!$~+1!#A:+!%X%$=d!&vg$=w!|x&!uk&=w!uk,O2eg037`S=xQ=dQ=gO2eQ3Ap-0Q6>!#8q&hO3g038eS=y!#9:/:!sG-S=zO4Q!sl&zO2!'a>,101eQ=ieQ<<Q=mQ=u!#9>+2}!td+2zQ=j!#9>~!#9>Z!#4v%!$~79!#_1/!'AJ&;af2!'@c-f!&<g'!#^lD!#\vV!#8C%c!#^xI!srG!%1%-!1&x&O3S={!t23:TO8S=|!'=-C!#P|:9hQ:a!u&/|!#:>O!%kJ,:v!&y|'f2O2S=}!~1%S=~!s/%Q1GQ=}f3!z2&bQ1rf!%a0%2!#9j?W!$X='Q2zfF!{h$O!&uD$!#8j~!#8jQg039iS>0Q2p!#8u~!#8u~!#8u:!$X:I:d!#8b]iQ1c!&S}&!#8Z8!$Wx'QO3S>!%AL~!%ALV!#8\02!#8^86O2S>!{Z'!#6x%>2!#6x+O2e!#7k&k!#8Y6lO3Q!#8T:lO3S>3!#8T'>3!#8T5m!#8T$pQ=tQ<<Q:N!tR%!|i$7E!#8M~!#8M^!%QXU!'+w+;U!zFP:YQ;W!z>9!$eG'O!#d=~!#d=~!#d=]!#3x~!#3x\!%gV17E!#Eoai!{v%f1!{t,!xz5Q!#4&~!#4&e!#4$73O2S>4!%DT$!#4$'4!u],!#4$,n!#4$6o!#4$=oO3S>5!#4$+5!#4$5p!#4$$s!#o`%!tm%7<!tZ+7;!#EV~!#EV]!#S]5!#Eb>!s+0T!#}V/!s21!sO0S!#F/-!sO/!#F;~!#F;-;A!#E/2!#E&]!#F_F!%=C$@!#|,'!$82:6!$9]~YQ!$?''Q!'U@F!#Gj<;q!#Gj3!#[-[!#[$0!z@8;WQ!#G|';zQ;{Q;|!#G{+4!#G{8!#ZsH!%7KPQ7;f9!#Z[1O;!u[$!#;d~!#;dR>0Q6I!#;j~!#;j~!#;ja;C!#;Wb!%jI%!#;P~!#;Px!#HT9DO2S>6!#HT16!#HT7q!#;R6r!#;R=rO3S>7!#;R+7!#;R5se!%7|'O4g03;?!sr/!#uZ$!su$O2S>8Q=hQ3CQ>8Q=l!s/'o!s/'rQ3EQ>8!#p>+S>9O4S>:eS>;Q>:Q7ZQ6;Q6;Q<EQ1CO2S><!,p_$>=Q>=Q6;Q!s7$p-0f0!sM+p-0f1g03<HS>>!+A2%6<Q1=Q5=!&6z+!#rl$W!#rlbR!s1,Q!#rl/T!#rlGf1O!$4_$1f!+#<%~1si301kn200112O00012112~130i311a!s?%31!s?'O12QpB0131S>?Q6<!v1%Q6<!v+%Q80Q6cO4Q58O4S>@!wB$=!sN7!yj$4!&9|+S>A!sS=0Q6e!s{+B!sN=3Q2o!sN+C!sv?38!sN+D!tF@y!sN+E!sN&!twA79!sW+F!sN=D!ut4G!tT@g!s{+H!tT'!uU@7C!sW+I!vM?6F!sN+J!|,$=O1S>KO3S>LO3S>MO3S>NO3S>OO3S>PO3S>QO3S>RO3S>SO3S>TO3S>UO3S>VO3S>Wg03=MS>X!{r&!-ZO$Q!+74$8kp,3FRf!+/v&kO2S>Y!$7<~!$7<Q!#9Q2!#D}%!#9V'!$AZ@8Q9Y!'}@,!#929Q1!1CK+5:!'RF~!'RF[>Z!wZ~!wZS!#Jg>;a!#Ij-S>[!#ImC!'ry`;w!#zR/!#rB%cO2O3S>!$GC&!#T6F>\Q64!#T-%`!t$'uO3S>]!#?c&!#?eHS!v>&1cQ:7f1O2S>^!#=_%;e!#s?&cO2S>_!#=W+_!+>6%rQ;ef2O2S>`O!%io7f0!#yr+!#y^$3S>!z+%!zn~!znSO:Q!#<jCR!#<jbMQ!$0c2!#<j%O!$0XH>b!#u:$>c!'l{-O2S>deQ!s&'7ZQ>=Q>?Q>AQ>VQ!#6D'1rQ5^!'to$>!xD$1UQ5eQ5^O!-?s->fQ2}!+K#'2G!#9V'1S>gp,4FRs!'Jj&>gO2S>h!#6y~!#6y~!#6y8=8!#6yM!vU+!#6~~!#6~ZiQ8o!#q{$yO2S>j!+Jc+2y!+Jc$>kO1S>l!s<%!sQ$!&fc$2y!y+%8j!sf-m!&fY+S>nQ8t!sB-oQ5R!#Ip+>m!$?/$>m!-F4/S>pQ8v!s\-qQ1e!tZ&2S>r!sg$!s7$!sg%cQ>m!&fr/S>sQ8x!sg-tQ>k!uI&5^!&fy,S>uQ8y!sO-v!sO,>mp,1S!sP,w!sa$C!t:$CQ!+N1$2yO2Q!v6'Q!+Ms'2yQ2zO!+Mh&!t$%x!&ig0!sc'!v,0!-S>%>x!v,0Q!+MS$!t:%!us/x!us&x!&ig3!sU+!uC'2z!&ig1!sH4>x!+M>-2z!s:&!ua%!-OX&>y!ud,5c!xs-e!ud%!sN+z!xr/{Q8t!sA,|!uj1z!uj&z!xq2}Q8v!s[,~!up1z!up&z!xe1?!us$!s['?1!xd-e!xd/?2Q8y!sN,3!u|-zQ5c!sN,4!s_$!s=$1!$cB&!#4[G!#478!$[$<!$bO4E!%xs2;k!s8'K!s+$LQ<lO3!+F3'!$b{'!${|9!+Ho+D!sn39M!sn7!$ck&O3S?5!#e%D!$c_$4!$|C=9S!+F],!$+I&7!s65!#T0%!$dh'!sA'3!saD=3!#Tk&S?6!#ejy63Q!$'s'S?7!#CgB;t!sxB!${~$:O2S?8!t'0O7O8S?9!#d%C!s=:!+EzU={Q!+Eu1?:!#rMI!%#m$`!uH,2jO2S?;Q9iO3Q=8O3!+Em'Q!+Eh$={Q;cO3Q?8!'nP,S?<!ufZ!wPE!#isK1iO2S?=!#H-G?=!wz6>!u:[:!#v[N?;Q9b!vv89uO3Q?=O3S??!#b;+!vv~!vvI6XO2S?@!vv'<r!te_!vIJ?;!v>7eO3Q?@!'u`-!uZ`{!#Mo+9u!+B`$?A!#N]M?A!|0&!sl+{!s/'!|f$;c!u%%=8O3!u',7O8O8S?B!$nWk!%%}0!#:I=5RQ1Gf8Q1ef7!#=L0?CQ>kQ!+BX'?D!#<E%1UQ:6!#G'+!#>w'f4!%%v$!#<`+E!#>\%=?Q1ef8!t,2FQ!sy,rf7!+CS-2yf5O2f9O2S?G!#@V'!#?Q,f9O2f=!#A\'!so'f9!sg,6O2f:!#C-,!sa&rf!#hb$S?H!tE&!s3$I!#RA'?I!uR1!sN$Q1Uf8f6!#MJ-!s$%!t'%!uI'J!s5/!s+2!#rk<!%'g;f0Q1efJ!#Cc$!un%<O2f<fCfJp,1Sf=fDfKfAfBfHfIfOfPO?S?K!yA$9i32!-`N$!+B\$32i33!s7&5!s7$3i34!s7&!yz$34i35!s7&!z,$35i36!s7&8!s7$6i37!s7&!z[$37i38!s7%!'%f$38i39!s7&1!s7$9i3!-e?&2!s7$:i3!-e?&3!s7$!#tw$Li3<2r!sZ%<i3=2q!s2%=i3>3H!+E&$3>i3?3H!+EI$3?i3@3H!+Eh$3@i3A3H!+F/$3Ai3B2H!tp%Bi3C2r!s>%Ci3D2q!s2%Di3E2H!uM%Ei3F2H!uj%Fi3G2H!v/%Gi3H2H!vL%Hi3I2H!vi%I!u$$!'+OH!#V_?>b!'x]8O2S?LeQ!s&&S?M!#U5,BQ>UQ!#dS2!'v|$!#dS'>YQ!#_o~!#_oi!#_Z~!#_Z=eO2O3S?N!#7{NN!#_Z'!#_LZ!#_B5eO2S?O!#4#+O!#_B$!#_8:Q!#^}~!#^}s>c!'nm-O2S?PeQ!s&'!{4,CQ>T!{4+!#W3$!+yT$!{4+s!{4~!{4\!$#/>!$y#9e!z#G:d!z#+!'3UR:g!y^&:f!y^%!'3I~!'3Im!#5uA3O2S?Q!'g2-O2S?ReQ!s&&S?S!ye-DQ>S!#5s4~!#5s~!#5s~!#5s~!#5s$!$im'!z\G=v!#5]u38O2S?T!#5]+T!#5]~!#5]~!#5]9!'_H,O2S?UeQ!s&'!zv,EQ>R!zv4!'^g$!#=k~!#=k~!#=k~!#=k4y!#=k$V!#=kNV!#=kvyO2S?W!{4,W!#=k~!#=k~!#=k:y!{40XeQ!s&'!#t0/QQ!#F3/FQ>P!{F4!'V}$!{F~!{F~!{F~!{F779!{F%Y!{FOY!{Fv79O2S?Z!{F,Z!{F~!{F~!{F<!'Sk,O2S?[eQ!s&'!{4,GQ>O!{4,>eQ>fQ7<!#|,'!#{x+>hQ>iQ>jQ>nQ>oQ>pQ>qQ>sQ>tQ>uQ>vQ!#t74!+h-%!#qQ+!'_''2yQ7;!'^x'!#oT$\O!'^x22!#t72?\!#qK$?\!#Yv/!'^x%2!#t72!sU%cQ?\!'^x6!#sm07;!'^x4!sH1?\!'^x-7;!s:&1CQ>yQ>{Q>|Q>}Q>~Q?0Q?1Q?2Q?3Q!#q`~!#q`2!#ot,!#m|D!#l/D!#iiD!#gw~!#gw0;@!#gw$!#g^6!#bH~!#bH:?CQ?EQ!#a,36FO2Q!#`t,!#_'rQ!#^O&pB21!+Z&$!/B<$!/B1$!/A~$!/As$!/Ah$!/A]$!/AR$3:!s+$!#]9%!s2$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!#\9oD!#\99]eQ!s&'!#4s+HQ>N!#EI4H!#EI~!#EI~!#EI~!#EI8g!#=%$^!#=%N^!#EIvgO2S?!$<R+?_!#EI~!#EI~!#EI:g!#=%/`eQ!s&'!#\6/MQ!#Ua/IQ>L!#EI4D!#EI~!#EI~!#EI~!#EI8C!{F%a!{FOa!#EIvCO2S?b!{F,b!#EI~!#EI~!#EI:C!{F0ceQ!s&'!{4,JQ>K!#dV3!'Hb$!#dV~!#dV~!#dV8!'pzB!z#%;C!#dV[;F!y^&;E!#dV~!#dV~!#dV/?Q!'>T-O2S?deQ!s&'<3!yW%O2!&z3>3>XS?e!#L=&b!$[-&@Q>WO3S?fO3S?geS?hQ?gQ5>Q5w!$ZM$?iQ?fO2S?jQ1MQ?ig03?^S?kQ2]g03@eQ=^Q3E!$c7%<E!#@#$CQ<E!,lp&!$J@$?lQ3!sF$1O3!$LN&!,}$1!,}11!s/$7R!&oh:!sk&7V!st42!st-!,N7&!,|`$!sj:!,~Y5!s/17S!sd7!sf62!,ON3!si$7NO1S?m!si>2c!tZ7!tW/2Q!-#x6!u|'P!u|=!s%$!-#Q4!ur=!u;7!0/v%!s$8!u|@!s/'?mO1S?n!sdU1Q!s\H1!tE9!s2%6^O1S?o!sm5!ss=!,Tc4!wV17A!st;!szI1!s>37B!su\!s{/!s%$!ua=!$VK:!s$5Q3Eg03AhO1O5S?p!,wp&OO1S?qO1S?rQ6!3Cb$A!s/LEQ3A!tH/S?s!uO$?!~w$Q:CQ<EQ88!$FS$!s<2!+z$'?t!sD65!sZ1!sJ8?!s~8A!s<8E!svFJ!s`8C!s<8P!$H/$!s<&!wD;S?ug03BmS?vQ2cQ<GQ=_Q2HQ!$\G^N!s1,!$\R%!$\G%P!xz<2Q>9O5S?wO7Q!#8g$xdQ?xg03D9S?yp,2fxQ2]Q?pQ?rQ?sQ?u!tz&>9p+04T!t|]O!u/4!t|&Q!t|;S?zQ7_!$^F$Q2!-jv%4RQ2eg03EDS?{Q84Q7PO1S?|Q!#:8+lO!#:F&?l!s/&80!sF,51O1S?}!s7-2O1S?~!s7-3O1S@!sY/4O1S@!#;D,57O1S@2!s7-8O1S@3!t='T!s/'U!s/'!-->%!s4&P!s`,7jO1S@4!s7-kO1S@5!s7-lO1S@6!s7-mO1S@7!s7-nO1S@8!s7-oO1S@9!t='A!s@-qO!u>-7r!tb,!se/t!sK0u!sK,!te'8J!s/'U!sO-y!s]0z!s40{!s40|!xc%!#>t$!s$7S@:!s?9!s$7S@;!#5'$FMS@<O1Q?qQ!%r^$!%t9'!%t$'!%so'!%s^'!%sM'!%s<'=]Q!%sE13l!#7H%<KO1O1S@=!'4_$!sJ0!#gg%!sB8n!s=85!sT952!s=93!s=94!s=97!s=98!s=87f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9!vw97o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!%{U2!s$cS@>!t9$eQ=g!s/'k!s/'n!s/'qQ3EQ=e!%0',@?!#K<%=eQ=eO2O1S@@!sL'Q!%10$>=Q<EO2S@AQ6<!s4%Q>JQ8P!uU%!s=0IQ8C!s=6HQ8J!s=6G!-;f+!sB4FQ8E!s=6EQ8A!s=6DQ8?!s=6C!t/>BQ85!s=6A!sY>@Q88O4Q3EQ@A!#6J<BO9S@CQ<:!#P4%5>Q6;g03GSS@DQ5w!'I5$2S@EQ6<Q!s9,Q!s[$O4S@FO2Q1MQ@Eg03H\S@G!#>e+67!#>h%!#@j4?z!#?Y&@HQ!'JD&8Q@FO3dQ68g03I]S@IQ16f0O1Q16f1!0b<%MQ16f2O1f1f0!'jG'6?f3!02;$?f3!-Jv$S@!#n/%!sI,2f1!sI%!%3z$!sc%6f3O1!sA$!$QV&@KQ@J!sB&4O1!t$$!sB&g03J;!0+M%3f0n20!%8m&12!s-%0i3J2b2pB013Ji3K2b1!s2$KpB012QS@LQ!uM4@KpB113J!s+$!s2$2QS@Mf0Q1<Q2dQ1TQ2cO1S@!->P'c!w;%!uM$!sK%!uO$Q1<Q@NO2O3d!'g%%gS@Of6!4+S$f2Q8iQ?iQ?f!s+$!#Up&!$zm$U!$zmbPQ!#CY2!#CN%RO!$zmG@Pf0O3i3L1l!vP$LS@Qf1Q?k!yg6@HO7f0O6ON!-UE-g03J_S@RQ@Pg03KdS@SQ@CO1S@Tf!1nz&@Q1MQ3AQ!3i}$3LhS@Ug03N0Q<Gg03O8O2S@VQ@TO2O2Q3HO3S@W!w2$!-Qq,!2K6%S@!1Qs+120!tP%P;S@Y!%>Q%SQ@PQ@CO4!-W/:!2N<%4!2Md$S@Z!-W2,!'Mz$!uA$Q?S@[!uA&\O2O1g03RAS@]Q@P!se$g03SHS@^!sJ&_O3!-UO%O!-SL/!-Xj/@R!xh&V!xhcQ!xs4!xh&S!xhJ`Q!wh0!w75X!w7'a!w72Q!w2+TQ@`!w2@V!w2&T!w2&b!w25`Q!v}%Q@]Q@`!s|&!vk9!-\UF!/Nm%4!/N=$S@c!t@-7Q!s@,!-Z>:R!v{$O2S@dO!-Z>Y!/Nf0@d!s=-!-Z>B!/NfES@e!ys,f0!yo3X!yocS!s1,R!yo0U!yoJf!yoCZ!yo'g!yo<VQ@f!yo@X!xU&V!xU&h!yo5f!yo/f!s|&!yo3!vZ0Y!vZcT!ve4!vZ&V!vZJiQ@Tf1!vZ51N!#<Q$!v`&!2R{%S@j!v`<WQ@i!v`@!2U|%4!2UL$S@k!v`+1!v`'i!v`/i!s|&!v`1!}IG!/Pm%4!/P=$S@l!}I4Y!}I@Vp!z<$2S@!0%4Z4!/Pf0@m!s=-!}IC!/PfES@n!}I0!yg+[!ygcV!s1,U!yg0X!ygJoQ@Tf3!yg86!yg-!0w@%S@p!yg<Z!uJ&\!uJcW!uU4!uJ&Y!uJJq!{>@!0{p%4!0{@$S@r!z++4!{>'q!{>/q!sS%!{>3!vN57!vN-!2W8%S@s!vN<[!vN&]!vNcX!vY4!vN&Z!vNJt!vN@!2[h%4!2[8$S@u!vN+5!vN't!vN/t!sS%!vN0!~dG!/Tk%4!/T;$S@v!~d4]!~d@Zp!y9$2S@!/;xZ4!/Td0@w!s=-!~dCaf1O2S@x!~gCy!~g0!yX29!yX$@xO3S@z!yO<^!yO&`!yOc[!s1,Z!yO0]!yOJ{!yO@!1&J%4!1%r$S@|!x?+8!yO'{!yO/{!sS%!yO1!uo/_!uo&a!uoc\!uz4!uo&^!uoJ}!uo@a!uo&!3y;$S@~!uo+9!uo'}!uo/}!sS%!uo-!|>G!#k%&!/VI$SA0!|>4a!|>@^!xX%2SA1!|>[!/Vr0A1!s=-!|>C!/VrESA2!#;|0!xv'a!xv&c!xvc^!s1,]!xv0`!xvIA3!xv@!1/l%4!1/<$SA4!wh+<Q!'yf-d!u>c_!uI4!u>&a!u>J5!zM-A5!u&%!zM0!uW9e!uW&c!uW&6!uW+!y;$7PO1SA7!sH,O4SA8!+Om'!s{/!sa3!v:+e!v:c`!vE4!v:&b!v:J9Q?|!v:+9!uC%3EQ@<O1O3SA:!vBB!2^\%4!2^+$SA;!u_+>Q!v:%!2^F&!{r%ef0O1QA8Q@LQ!#\]&7QQA7!,7;&P!#\U17Q!#\U'A7!#\U/!#9O&O!sM$P!4\q&<!sj$dO3QA7O3Q8iQ1=QA7!~~$!u:9!14V%4!13~$SA<!u:+@!+F+$!14?&i3M1bpB013MSA=f1Q7Qf0O6!s~;!/^@%4!/]h$SA>!s~+?!#4q%!/^&&g03TKSA?!#5lCi!sy&g!sy&@!#5l3g!#5l?!{6%O2SAAO1SAB!#5oXfO1O1SAC!#5r+A!s@-!#5rBk!#5rFD!#5r&f@Q<<!|[1!wf-!uk&!19$41Nf@!+0N$AE!uu,cp!'8?%AFO1SAGO3SAH!s[3lO2SAIQ2qO3SAJ!sD3sO2SA!+Re$!4L/$AL!sI3vO2SAMQ2~O3SAN!sD231O2SAOQ34O3SAP!sD37O2SAQQ3:O3SAR!sD3<O2SAS!wO,e!wO%TO3SAU!wR'F!sC-2SAV!sh,AQ3>O2SAW!u5/!#b-%SAY!wu01NfB!#Ih,!1;M5SAZO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbf0Q<<QAHQAag03TeSAc!}L$E!#5c/h!#5cbc!s1,b!#5c/e!#5cIdg03UCSAeQ@;!yT$O2O1QAGf<Q2hO1SA!%qk$=QAGO2SAgO6QAH!#3i&B!vU$MQ1=!#Y{$!z1%e!},$O2O!+NX$13M!si'B!v{$fA!t7$f0O6SAhi3N1!$ZV$N!vP$JQA`Q!vK&I!vK&AdQ!to&l!to&2qf<Q2lO1SAi!t+&2qO2SAjO6QAJ!to&2q!to/2q!t^+Aj!tV&l!tV'k!tQ-LQA_!tQ'K!tQ4s!tQ&!yg&f<Q2sO1SAl!tV&!z#'2SAmO6QA!,4z$!s>+!vQ3b!vE,SAnQAm!th&s!th'o!th-NQA^!th'M!th4v!v;'~f<Q2vO1SAp!v;'~O2SAqO6QAN!v;'~!v;0~!v;,q!tQ&v!tQ'r!tQ-PQA]!tQ'O!tQ33!%B9$1Q34f<Q3!}a$s!tQ&34O2SAtO6QA!-3%$=Q34!tQ/34!tQ,t!}s&1!tQ'u!tQ-RQA\!tQ'Q!tQ47!tQ':f<Q37O1SAv!tQ':O2SAwO6QAR!tQ':!tQ0:!tQ,w!tQ&7!tQ'x!tQ-UQA[!tQ'S!tQ4<!|U'Tf<Q3<O1SAy!{j'TO2SAzO6QAU!|U'C!y&3!#;7$!#HZ$!|P1C!|P'3<!te'{!te-YQAZQAV!&Cd~!&CdSQ1!#4E$!&b?H3!'BJ$!%\P&:Sf3Q9T!'Yed!'Au&=6O3SA|Q!%Vb+!zU$!&7a&!$m5B!t3@A}Q63QA|!sr4!&BV85O6!$lrU!,Mi1c!'?5$!&1X%!'?G'3!'RB$f5!#:]'!$ZF1!s+$!$l1$Wf0!#;H+YQ!4c40p+05<p+05;!zU%5>O1fHfeO!tz%!$TT~!$TTQi3O3Hc'!|>$O!#=o$f:f1g03VGSA~f1Q!4d#%!4df@!4c|'Q3GQ68f0O5O2i3P2Hr!t%$!/4-$0!'56-!s$'i3Q3Hm!tc$3Q!tc$gi3R4__rc!s:$!x;$3Qi3S4Hinv!s4$S!/55$n211100001012!s/$0!#Ml$gi3T3Hf!tJ%T!sSEU2H!t5%U!sRC!s+$1!sL'0!sL-122000i3V1e!u-$Vi3W5Hacc!uQ%Wi3X4Hac!uK%Xi3Y4Hso!#</$Yi3Z3Hfb!s3$Zi3[3Hv!s3%[i3\5Hpin!sk%\i3]4Hsc!%Og$]i3^4Hsc!%OD$^i3_2Lt!u=$_!$'I$cQ7!2M?%4!0cE$!+pM+!/Jv&!+R0+!+RB'!+RT'!+Rf'!+Rx'!/I$<!+Sh+!+Sz'!/GP3!+TX+!/Ff,3HQ8RQ8PQ8VO4SB0!$0@'3SB!s'$2O3SB3O3SB4O3SB5O3SB6O3SB7O3SB8O3SB9O3SB:O3SB;O3SB<O3SB=O3SB>O3SB?Q!-kr1B>Q!-Il1B=!,<D0=QB<Q!-8?1B;Q!-&I1B:Q!,r_1B9Q!,c$1B8!,c$2B7!,c$2B6Q!,WD1B5Q!,Og1B4Q!,>H1B3!,>H2B2Q!,/61B1Q!+v3-!v|,!+v3%!+u|%cf!+yx&JO!/=n&!+u|~!+u|k!+uba!$m[$;!&uv&SB@!#9t'B@!#9ZN!#9Q/<uf2O2SBA!$m%$f3!$l`6!#9@$f!,/u,p!+uE'!+u;~!+u;[!+u0~!+u02!&QfZ!'36>1!%zA4CQ!+FA5Q!&;:5!'\|c!%K?%7!#AfI!'8I~!'8I,!$o48=;Q!+o/0!sdQ<Q=E!sd-!+nD-!%10e!'8s6B012|!xlEBAQ=HQ=IQ=JQ1Gf=Q;}O2Q1Gf?!%lw$!5=X1Q1Uf6f7O2SBBO2Q1eQBB!+n-J!#Dd<!'[xG!s+$|f!'R%0!3B\$!s8$p+04`O2!&^@B!s^+p!+no'fJp!+nq4!$+k$OA!wQ$!#3y~!#3yP!+nq5cQ<2Q<1!+n[4B0O4eQ!+nKDQ!+nF9B?O3O4SBCeQBCQ!+nA$!+n1'B0Q<9O3SBD!+l45BDO4SBEeQBEQ!+et'<NQ<eQ!+U`/!+A@,!+7+-!+-$~!+-$p!#6N>=2!+U^2BF!&0@DR!'lg1!s29!'mV93!sa<!#Rx02Q9SO4SBG!#RkF!#5&::!&je1!sdP;n!++3_p!++3_sQ!+'p]==!#:t@=7Q9!,%6,!'7c1O!'mG~!'mGA!#7j$!+$2%4!/@r$Q!'lj$!+$<%:0!+$2&:0f<O2Q;~Q:!#7z}!&no-!'~xIp+04b!'~l;O?!ve$!#DQ~!#DQQp!'~g;!'{>~!'{>n!#4d3!#3L&!#D<'lf5Q!#3RH!,7BD!,6'D!,4tD!'xh[<r!#a1Ae!#F0/!&|n-FO!'UE~!'UE9!&yC+ef4!'wr&f<Q1cf4f!0@#%ef5!'wxH!}|C!}v:!#BZ&a!#BZC!}q'!}{%!'wj6V!'UZ~!'UZXO4Q!'n@1!'i<%Q!'f]%!'dm$!&qu$!%5o$!%5\&!$]`2!%%~L3HQ!%%~4BHQ?uQ!$}G+BIdQBIQ!$}B3!sN%!$}B0!$|-;Q!$|%%VO1SB!$wp&!$|%B!${y'!${q'!${i'!${a'!${Y'!${QT!${I'!${A'!${9'!${1'!${%'!$zy4!s|'!$y,OBK!$1-&Q?qQ@>Q@?Q!$n&,@BO9SBLQBD!$%}%5>Q!$j@3!sF$O4SBMO!$j@%Q!$j;1!wa%!$iw/BM!$iw$Q!$f58!$d@6!sl'!$d@6Q@RQ@PQ@SQBLO1SBN!$d67Q@UQ@VQBNO!$cz'BOQ!$cc3Q!$c^0BL!$481!$cD7Q@[!tJ&P!$?k'!$c:$Q@^!s@&Q!$c5I@`Q!u80BOQ!$aGB!ts5!$a,7!tk-!$a,%!tc:!$Ad;!$`k0Wp!$`k-!$^d:@f!uF5!$\vA!uF5!$\\7!uF-!$\\%!uF4!tR'iQBN!$[,,BOQ!$ZhB!tR5!$ZN7!tR-!$ZN%!tR2!vj=l!vj4!$Z4'!$X,4@oQBN!$VV,BOQ!$V9?@q!u86!$TH7!u8-!$TH%!u83!t@,!$T'>@t!t@6!$R:7!t@-!$R:%!t@0!vP=v!vP4!$Qx'!$On4BOQ!$OZ?@{!t~6!$Mi7!t~-!$Mi%!t~1!$Mi0@}!s~6!$Kx7!s~-!$Kx%!s~-!u|<!$K^0!u|$!$K^'!$IW<A3!td5!$Gf5A5!td-!$F7&!td0!sf/!$Eu2VO1SBRp!$Eu-BS!$EuJA9QBJ!$'}$!$D17!$Co/!t4%!$Co6BS!$Co/WQBR!$Co&VO!$Co1W!$Co'BR!$Co=V!$Co,V!$Co$BR!$Co'BRQ!$Bx$W!$Bx3!$B^0!wq$!0yb'!$BY:!$B?0!sZ$!$B?'!$@2L!s^$!$@2'!$;U/Q!$;P1!$0E$BK!$9t-QAfQ!$9b&AhpB!$8lEBK!$8l-QAiQ!$8Z&!$8&IBK!$8&3QAlQ!$7k&!$7-IBK!$7--QApQ!$6t&!$6DIBK!$6D-QAsQ!$62&!$5ZIBK!$5Z-QAvQ!$5H&!$4pIBK!$4p-QAyQ!$4^&!$3r7!sj&W!sj&!$@g$i!$@gbdQ!$@r2!$H>+!$@gE!u>'>!x?1f=Q3>O1!xC&X!$=01!$<m'B!s_$f0!$/K$3Ni3`2_HpB013`!$,p+Q!$,k$G!$,?-p!$,9A!sv$!$,2%!s2$!$,&%p!$+zGp!$+sGp!$+mg!tl$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^i3a2Ge!tP$af0O1n200213M!t'%2!t4$!s'$i3b2b!t3%!$,6$M!$^aF!4gD%4!4gD84FQ7L!,UG$!4g5:7!5iaW!t&$!$^Y/7L!s=-!$OeB!4g5OSBTeQBTei3c3X48!vi$ci3d3X7!yt%d!xH?!$3z$e3X8!s`%ei3f4X!#XV%3f!$3FDg4X136!sT$g!sTEh3X8!s3$3h!tdEi3Q3!u9%ii3j4Q15!s4%j!zC+0!sa;k3_H7!sS$ki3l4Q20!uG%l!z~7!tq1m4Q2!s4%3m!sTEn4Q19!te%n!uuEo3_H!vJ%o!t%Ep3_H5!sS$p!t$Eq3_H4!sS$q!sSEr3_H!$DV$r!tUEs3_H!uW%s!sSEt3_H!%;`$t!tUEu3_H!w/%u!t$C!sL$`!yIEv4H17!w$%vi3w4HSPL!s4$w!yJ?!t05!yp=x3C!/q^$3xi3y3C!2Gk$3y!s+%i3z3MZm!s3$zi3{2T!#8`${!v_%i3|2A!tm%|!t_Ci3}2A!xn%}!u3Ht!sLH!w1R!xY=~2A!xX%~!sRD402A!s2$40!sR?2!tL'si413SST!sY$1!t,E23SPB!sS$2!uTHt!sLH!vHk433SSS!tm$3!sSE43RTC!sS$4!vJHri452MP!sX$5!t,E62M!tY%6!uTHs!vn~!vn\73Hsc!u;$7!sS'!~p<482H!vm%8i493HGR!s3$9i4:2MF!s2$:!t@E;3HAG!sS$;!sSE<3HRD!sS$<!sSE=3HR!tn%=!sSC!sF+!~=?q!sLHr!sLHs!sLH!xk~!xk1!x>%>3HS3!vO$>i4?3HRZ!s3$?!tzCi4@2H!#3'$@!yL+!#84:4A4WlbspB214Ai4B3HHI!s3$Bi4C3Hfl!s3$Ci4D3HFK!s3$Di4E3HKF!s3$Ei4F3HIN!t=$Fi4G4HOU!#4}$G!twEH5Hstrm!sU$H!yYEI3H!#5T%I!sSEJ3HH!z[%J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2H!#44$M!sREN3Hsp!sS$N!y4EO2Hl!sR$Oi4P2H!#3+$Pi4Q3Hpb!s3$Qi4R3Hp!t,$4Ri4S2P9!s2$Si4T3P27!s3$Ti4U2P2!s2$Ui4V3HX!s3%Vi4W3HX!se%Wi4X4HFR!zN%Xi4Y3HA!#3[$Yi4Z3HDI!s3$Zi4[1!tZ%[i4\3lft!s3$\i4]5regs!su%]i4^1Y!s1$^pB012Pi4_2m1!s8$_i4`4regs!s4$`o").
Qed.

End Walk.
End FXG.
