(* PROOF-ONLY EDIT e3 (          ,                 ): LiaFastL step 3 + the one-pass keep_arith of the placed ASan twins'          edition; no statement, Definition or Lemma changed *)
(* COMMENT EDIT cf (          ,                  ): 2 comment pc name(s) of the first edit that the text's own `f + off` does not confirm written as `<11-15 pc>` *)
(* PROOF-ONLY EDIT e1 (          ,                   ): HIS at numerals for lia (hisN), keep_arith before div_mod_to_equations; no statement, Definition or Lemma changed *)
(* RETARGET     (                            ,                          ): R1 x1 R2 x1 : the 11-15 image's decimal literals -> the AU image by name (         / R2 of              's                ; meanings in the rules file) *)
(* COMMENT EDIT (          ,                      ): 2 absolute 11-15 image address(es) inside comments written as the containing Both function / object + offset; code unchanged *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
                   
(*                    (both;           's piece                               section 3): deflate_slow on the BOTH
   image, the match arm's tally counts (mB, f + 0x9e0 -> f + 0xa88, <11-15 pc> .. <11-15 pc>: dyn_ltree[lc + 257].Freq++
   and dyn_dtree[d_code((dist - 1) & 0xffff)].Freq++, &_dist_code pc-relative; UBSan's pointer-overflow checks against
   the complements of &dyn_ltree / &dyn_dtree (SP + 96 / SP + 40) and its bound check of the code (<= 60)) and the
   lookahead / prev_length updates before the insert loop (mC, f + 0xa88 -> the loop head f + 0xaf8: sym_next and
   sym_end read for bflush, lookahead -= prev_length - 1, prev_length -= 2, max_insert and strstart + 1 computed).
   Template D6A/DSlA6a_14.v (ASan f + 0x868 / f + 0x8fc; its run lists do not apply). Kit: Both/D6A/DSlA6a_1
   (                   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DSlA6a_14 () := KReplay.lz_vm "#%w2C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DSlA6a_1=DSLOW_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w5TABFL!{325Logic2eq00C8!{'[PropExec4getrK!|_D!}t>1Z!}m/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3mul!sC=add!sC=po!s}>sub!we83and00!s^<2le!vp@1!s`>t!sB<6moduloC!#51j6ZIface7arr_getC!#61w?ds_dyn_ltree_fc!t4~yn_d!t4'!z1^7BitsLib2BR!~Sn6Segs6a8s6a_segs!#8kxFd!v~y>ds_lit_bufsize!u3yRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1$!#<69x00I!~l[4LibA5ExecF7mstepsF!#=+gmkst!#3bt7s6a_romC>!}Tn!#A:&3FXG4Walk5mB_st!#HP;3nat00!#6~^6MemRel4cel!#=j<6of_na!tU=4bool!tVa9!#?a$Tac6reg_inK!t;<list!#A]3!sF31K!t{A2!#:Sf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!~nl9TreeM!s0$tree_len!t{i9dsl_pendA!{3f9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#G`7notK!#TmB2!vDf5cell!xyi8p!#>~%K!#5L?2!sEA1!#I/wlen!uZh6p!#@R$!srjhea!z_aZ!#43&z!#43q6p!#A#$!tkg9zsl_inpu!#=dn<DeflBlkApi6a:zsl_outA!#X%o!#HC+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_outC!#6N;length!#HKx:cs_out_!#Lh{<cs_avail!#@`c!vN'5zp_in!t|y8cs!~it!yR,5dsh_K!t%x9dsh_flush!#enx6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}d&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#CFd!|-'8z!#D<&!#idmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#JT75proj1!xRr9!tE&ok!xXq6uar_o!#He\3Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#s\A7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!|1r7A_SHGOT!s}wVAR!#7[rSHB!#wr<div!sC<4lxor!#wY?3!x#n7TrApi6a6ubt_S8!#D_xUBT_d!#?F_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O+x8apart_ijI!$%L<0C4!z#&9micromega;ZifyClasses;rew_iff_rev!#;62Peano2lt!siB5mkre!#j>34Znat5Nat2Z6inj_lt!$'B72eq01I!t/5:ZM!t:,!sw$!vT$!$6/=!#iQ$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#nlA1!sxA=!sx0C!xo<4fin!#a__:FillWinMem5!}P$!|^,5Lists7ListDef3nth!xk=prod!#s5]!#43'!#]6%_free:zr_!#PS%K!tGA1!#>Tn!#wY&9dc!#Dl$L!v~_7RomRead9rom_clear!#Px_TreesRod5tr_l!#7Gn:!t$'6a3R6a!tslhi!sqh8tr_sdes!$4ny;dist_code_a!$7-~!$7-&dl!$7-~!$7-&!t4{=ds_bl_!$9H~!t20!u>{;!t2%count!$3C~ap!#dayds_depth!#>}?2!#>_E8!sJF5!#<[H3!#=MD2!sIE3!$0S~lk8lxor_m1T!tXE7!#YG76eq_ind!sB88!sB%_!#=M+!#E4'divAZplus_mod_idemp_l!#I1j5_free;mod_pow2_le!#Nn;=!sK%s_bou!#>~a!$J?+6zw_eqm!tC<7mod_mod!z&F7!z&I1!#Jb75False!$J==8ltb_spec!#@^;8BoolSpec!sl>3ltb!~6y@set!$Gu0!t5~!$J:v!$&?-s!$LHm!s~&6wrap16!$:;<shiftr!tEl!#?l$Tab?!#>e+!|G$!#6v?!#5_E4!{qF3K!#H_96Forall02I!}u^6!}u%8sidecond!$>ya!st'c_deno!#yk_!$>=+3mkE!#}9;3app!t5i6NoVa!$4``!ss,2F!$A2i3F0'K!xOo5K!#8<h4e!#=a$!sto;!stp8!stp3!stp1!xBp1K!$n'?5Instr;branch_!xtv9!stp:!uDT2!sXT6!wFp3!stf6!#X9$01!#3>h=symex_read_le!$S:d3rdn!#DVi2ed!$EXC1!$v=:?!s<26BvBase=bytes_le_to_ZK!#_B?!#eq/2!#E@C5Psatz06!sOK4!#>6=3Pol!#c<E!sp&!tjL5!sOK7!v8N1!#@'E6!#@rD5!$[^8or!#H%=9mod_small!#nAn!#u<$Sym6sh0_rd!v&N3C3!#|?$7tactics<f_equal_hel!#?f_!$MD%<cell!}d%at!#RZ~lk6img_S!$vOpKBase6a8IMG6A!$8ap!t'3HI!v=~alk7img_PBL!#Q}<div_mod!#Sc@neg!#Sc%!sM'5!ym$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Qf;:comparison!|e>7!sL%e!znf!#6n%!zo'!#N$sA!$G`$!#N&,!#bEy!t6/!%$Lw9sh_apartS!#O/B1!#N9e9scs!#N:n=!tj%_of_rev!#{S73and!#@Dj7pins_okI!#D~n0!#@Fjvv!u\i8vb_go!#Pzk8f!sup7rg!su$I!#FRl!#VSf7flat_ok!#U`<s!#cP`!u&'sok!t5@fst!$+e=9is_nonneg!#}K59SatDivModCZ_mod!sP&!sW'!#7^:>pow_pos!sNC:pow!tKJdiv!tK2!#H>I>Riscv!sE+8store_ok!z:i>!#K|$!s{'!#Di2!$1R%!#fZ5!$1/3e!$@Q@;bv_unsigned!$2HA7!$33%!sMB9and_morph!sOB6eq!su%!#mQ6!$4C$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$5ADapp!#eD<to_na!#9fi8!#4'%!#4z\!$~r,6acc_in!sqg<rng_acc_litZ!#EW~lk3FRf!t0~alk4FRsd!u;~!u;%s!t0~!t0%!$,1_7!z2%F7accs!#4oa!sr'8run_accs!#Dwv5dslCA!#Lk~lk7MBDIRNL!~'i;entry!%N'$!v}g<symexF!$;f%!#>%d9sym!%Oq%1!#cHo<!#Arfs!v\$!$U+]!sr51I!vSp!#C]f3run!%T5=N00!#=_@5bv_eq!#E6freg!~fc!w5+_reg!#H]jchang!%,E`!st-sr_pi!%0q`!u\&5sr_i!#H@ginv!w?i4s_pc!snf9mem!#SLd!vF+_log!#kH[7CatExec6wbytes!#j6RZ_to_le_!sc%!#5;h6szwrap!$U5xDI_st_fcK!$<?xtree_id!%2+m!%:`+4toff!s~v5tsiz!#<0\!$Z@78sxaddm16!$AQyset!$Cg~!x8'!y>~!y>%2!$r&x9AF_!~/&!~wcD!#cI%!~Hl!#fa%;sub_frang!suhA!su-_later!s{f@!s{/here!$_U9x!$U9o!#4\+7DI_eqs!%DDf@cell_write_oth!v=a!#>/+:!%Lj$_sub!#o8@pos!sG<Bdiv_lt_upper!#o=1!sR3?!$<'$_!sz%w2!#Kw~!#Kw&FL!#3jx6d_code".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m a n _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_1.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local (carried by            from the ASan twins'          edition) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
From Ltac2 Require Ltac2.   (*      the one-pass keep_arith below (Ltac2 module); Required, not Imported *)
(*     (        's edition of the ASan twins, carried by           ;                     finding (1): keep_arith was 19.5
   percent of DSlA6a_15's run): keep_arith's filter in ONE pass (          's form). Newest first, each Prop hypothesis
   that is not Z arithmetic in is_arithZ's sense is cleared unless another one still depends on it; Control.once: no
   backtracking into the filter. *)
Module A3Arith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | @eq Z _ _ => true
    | ~ (@eq Z _ _) => true
    | Z.le _ _ => true
    | Z.lt _ _ => true
    | Z.ge _ _ => true
    | Z.gt _ _ => true
    | _ => false
    end.
  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if Constr.equal (Constr.type t) constr:(Prop) then
                       (if is_arith t then ()
                        else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                     else ())
                  (List.rev (Control.hyps ())))).
End A3Arith.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Local Ltac unfold_frame6 :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 5104) 5104.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*            's                 edit (    , proof only; carried by           ): keep only the Z-arithmetic facts before
   a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac keep_arith := idtac; ltac2:(A3Arith.run ()).   (* the one pass above (Module A3Arith) *)
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
(*            (proof only): HIS at a numeral type for lia, the numerals computed here by vm_compute (     no
   address literal in the text;               's frisN form) *)
Local Ltac hisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  constr:(HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_div FRpd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_div FRwd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_div FRvd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_div FRhd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_by FRw
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_by FRv
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_by FRh
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.sh_apartS a lo hi _ _ _ _ H1);
                  [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia | exact H2 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia
                  | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runC_open = runC with symexF_open; runC_tail = runC's own tail *)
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*             (    speed,       sdcp1b): ob_acc / ob_sc cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
(*               (proof only): run_cfg with symexF left open (its six obligations closed at the call sites) and its
   post step run afterwards on each goal (dfl_post): the same tactics in the same order; each wrapper W gets W_open
   right after its own definition (its cfg may be defined between run_cfg and W) *)
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(* symex_store_auto with its targeted last case only (the general case tries apply + lia on every hypothesis) *)
Local Ltac store_fast :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    match goal with
    | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
    end ].
(* symex_store_auto's steps with each lia over the arithmetic hypotheses only (keep_arith) *)
Local Ltac store_ka :=
  apply symex_store_ok;
  [ keep_arith; lia | keep_arith; lia | keep_arith; lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    match goal with
    | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; keep_arith; lia
    end ].
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold_frame6.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MF;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; unfold_frame6;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L64 & L256 & L248 & L240 & L224 & L232 & L184 & L128 & L168 & L72 & L48 & L16 & L56 & L24
                      & L200 & L8 & L0 & L208 & L88 & L96 & L32 & L40 & L80 & L176 & L120 & L112 & L136 & L104);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in L64, L256, L248, L240, L224, L232, L184, L128, L168, L72, L48, L16, L56, L24, L200, L8, L0, L208,
    L88, L96, L32, L40, L80, L176, L120, L112, L136, L104;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_S8 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LREGSL S sp).
Local Abbreviation LSPL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LSPL S sp).
Local Abbreviation DREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FNREGSL S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Abbreviation LTREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LTREGSL S sp).
Local Abbreviation FLREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FLREGSL S sp).
Local Abbreviation MAREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.MAREGSL S sp).

(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL in K;
  destruct K as (K64 & K256 & K248 & K240 & K224 & K232 & K184 & K128 & K168 & K72 & K48 & K16 & K56 & K24
                 & K200 & K8 & K0 & K208 & K88 & K96 & K32 & K40 & K80 & K176 & K120 & K112 & K136 & K104).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap8_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap16_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32_mod; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm8_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm16
               | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff]; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize]; lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                            ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ?a ?a => reflexivity
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo; repeat first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *; lia
                                              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m ?a0 8 _ |- _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.length_code_bound i); lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(** * both: f + 0x9e0 -> f + 0xa88: dyn_ltree[lc + 257].Freq++ (a0 = 4 (lc + 257)), then
    dyn_dtree[d_code((dist - 1) & 0xffff)].Freq++ (dist in a5; &_dist_code pc-relative) *)
Definition mB_st (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (lc D : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.d_code ((D - 1) mod 2 ^ 16) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_dyn_dtree_fc
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_dyn_ltree_fc Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) (lc + 257) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) (lc + 257) + 1))))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc Y) dc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc Y) dc + 1))).

(* both: the read of a complement cell (SP + 96 / SP + 40): its value is the 64-bit pattern *)
Local Ltac cmp_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H | reflexivity]
      end
  end.
Lemma lxor_m1T : forall x, 0 <= x < 2 ^ 63 -> (Z.lxor x (-1)) mod 2 ^ 64 = 2 ^ 64 - x - 1.
Proof using.
  intros x Hx.
  assert (E : Z.lxor x (-1) = - x - 1) by (rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp; lia).
  rewrite E. rewrite <- (Z.mod_add (- x - 1) 1 (2 ^ 64)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Definition MBDIRNL : list bool := [false; false; true; false; false; false; false; false].
Definition MBDIRFL : list bool := [false; false; false; false; false; false; false; false].
(* vars: 35 lc, 36 D mod 2^64, 37 the length code's count, 38 dc, 39 the distance code's count *)
Definition MBRDL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EZx 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 212)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 212)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EZx 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2504)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2504)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat)].
Definition MBPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 257)) 2); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].

Lemma mB_blkL : forall regs m1 m Y D lc,
  DI m1 m Y -> AF m -> SPLL m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.TABFL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((lc + 257) * 2 ^ 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  0 <= lc < 29 -> (D - 1) mod 2 ^ 16 < 32768 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) (lc + 257) < 65536 ->
  (forall i, 0 <= i < 61 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc Y) i < 65536) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x9e0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xa88)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (mB_st Y lc D) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 14; 15; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_14 ()) [] "#H:2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1DQ1Dg0062S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Fg008lS1Gf4f3f2O<g00:KS1H!s]:Q1FQ1Gf4O8g00;fS1I!sO%5flush!sI$f5O4g00=?S1Jf6O1g00>YS1K!uR%?3S1Lf9g00@:S1MQ!v\$@]S1N!vJ$!vo$OO1S1Pg00A;S1Qg00AWS1RQ15Q1PO2dO3O2g00B:S1Sg00CDS1Tg00CaS1Uf4Q1NQ11!ss$!v|$VO1S1WO1S1XO2S1Yg00D>S1ZQ!t@&!wd&[Q1[O2S1\O2O1O3Q!t~$Q1Lf:Q!tt$!s}'!s%%!s[&]O1S1^O1S1_Q1QQ!tr&_!tr$S1`O2Q1Sf6!sv1;!sv'[!sY-[!uM&Q!uH$D[S1a!w5&N!yb1!tM%!vD$bO1S1cO1S1d!t\%eO1S1fO1S1gO2S1hO1S1i!tI/<!uA-!zG$j!tQ-j!tQ,!tD4!s%D1!s%F!vF$kO1S1l!t~%mO1!s$1S1nO1S1o!s>3!sH/p!s,%qO1S1rO3g00E8S1sg00ESS1tg00EoS1uf8O2S1vg00FMS1wf8!y,-!w|$xO1S1yO1S1zO2O2Q1wg00FiS1{Q1af:!sU$3O1O2Q1Z!wr$NQ!}n%|O2S1}O2!vC@!z3$~O1S20O1S21O1S22O1S23O1S24!u:$25O1S26O2Q1sQ1tQ1ug00GIS27!~$%HaS28f<O1Q1Uf:Q!z}$29O3S2:!t~$Q2!tt%2Q!sp%;O1S2<!uC%D!sz+f0O2S2=Q1wf0!uz-^O1S2>!tV%?!sZ%!sW&Q!tN'JGS2@f?O1f1O3S2A!tC&AQ!t3%!#49$i201ipB1120f;Q!#4$G!#3I%@f?f>O<Q!x&$KmS2Bg00M4S2C!vx:1!s/-!s%5!sA+!}Q%2DO1S2EO1S2F!yY22GO!yn52H!x>=1Q2GO1S2I!s\5J!tz<!sT7Kg00NOS2L!v8=O6S2!v]2Q1Tg00OgS2N!sQ$O1!tC$7O1S2OO2S2Pf@f?O;!vh%QLS2Q!wLMAf@g00RdS2Rf?O1g00TDS2S!s2&UbS2T!s2&W@S2Uf?O1O?!yB$K!y<%X^S2Vf?O1Q2V!tm&O3!sG/Z>S2W!sG%W!sG-KQ1DQ2N!s?%!uO'O3O2O2O2g00[aS2XQ1>Q1>Q2XQ1B!s%$sg00\;S2YQ2Cp,3RNGg00]IS2Zp,2fxfEQ1MQ1<!w\71!s/11!s/1!s%%!vr$[O1S2\O1S2]O1S2^!x0/_!xC3O1S2`Q1QO3S2afCg00^PS2bO5Q!ta'1!ta7!{21!s}9c!s}&df0Q2bO5S2eO4!vx$!|tNDf0g00_jS2ffBf@fAO3!}&$Q!#=xB0O8S2g!sP$Dg00aNS2h!s1&mS2iQ2CfFf2f1f0O5Q1tQ1hf3O2S2j!s3$Uf4g00c5S2kf3O1O2!t%$O2S2lQ!sc%6f5f4f3O5!#3N$!#@g%2m!#3]&11vpB1121i221w!s1$2i231a!s1$3Q16Q15O1S2nQ1Kg00cUS2og00d5S2p!uk$eBS2qQ2n!#;;&P!vn&rQ!s=0NQ1xO1!sB$!s?1_!sV&s!s=1|!s=$g00ebS2tQ2n!zu$!s$$S2u!zz$fBS2vO3S2w!#<j+3f1O2S2xQ1LfGf1O2O3!ua'41r!uK$4!{c%O2i251MpB0125O2i261R!s3$6O2f0Q2BQ2CQ2HQ2JQ2KQ!#3432PfBfA!~m$Q!~hODfCQ2RfBO1Q2S!s,%T!s,%UfB!~T0Q2V!s?%!~O6Q2W!sB%!~J7B!~J7!tvSEfDQ2RfC!tv%!s,$T!s,%UfC!tv4C!tv>C!tv;C!tv5Q!#4;6Q!#46,!~N+IQ2afG!}h$Q!}hWHf0Q2ffFfDfE!}c'!}?'Q!}:$!|P&J!}5+!|D'!|?%!|:%!|5&2nQ!zD+!z;%K!z;/!z61!z1'!z+/!w`NGfFQ2RfE!w`%!s,$T!s,%UfE!w`4F!w`>F!w`;F!w`6!s{/G!s{>G!s{;G!s{3!x[MMQ2afK!x[]L!x[%JfHfI!x[@N!x[YO!x[P!ve+I!ve>J!ve;J!ve4!s]/K!s];K!s]1!wBMQQ2afO!wB]P!wB%NfLfM!wB@R!wBYS!wBWWfM!vG;N!vG1g00fbS2y!#8\CPfOf=!#H7&gmS2z!sY/fP!sR'fOO8!sK%i>S2{Q2C!sB%fO!vz$g00jNS2|fOO1!s5%kkS2}!sM'p!sM,m:S2~!tY+fP!yW$g00nGS30!sz%g00oQS3!yr&30fPg010_S32p,1pO1Q2!s\$=g0122S3!u|%A!sw&0O1g012KS34Q1@O1S35O3O1S36Q!sP'fRf1O1Q!s?%!#<V&71x!wM$7!wM'O!#9w+!v21Q!v2+P!v2$Q!v,%!s=$fP!z%%2|fP!v$$Q!u{%Q!sV&!sC%!uv-Q!u[+!sf$Q!ul-QQ!ug3Q!u;/S!u;4!u65!|>MVQ2afT!|>]U!|>%SfQfR!|>@W!|>YX!#:7P!wx1S!wx+R!wx/T!wx$S!wx+S!wx/T!sV$S!wx5T!wg+T!wx3T!wxAV!wxG!tl+U!tl$T!tl+T!tl/U!tl$T!tl5U!t[+U!tl3U!tlAW!tlD!ydMZQ2afX!yd]Y!yd%WfUfV!yd@[!ydY\!ydQ!wV$W!wV$V!wV+W!wV/X!wV$W!wV5X!wE+X!wV3X!wVAZ!wVE!tW%X!tW/Y!tW$X!tW5Y!tF+Y!tW3Y!tWA[!tWB!y,M^Q2af\!y,]]!y,%[fYfZ!y,@_!y,Y`!y,Q|fZ!wA/\!wA$[!wA5\!w0+\!wA3\!wAA^!wAC!tK+]!tK$\!tK5]!t:+]!tK3]!tKA_!tK@!xdMbQ2af`!xd]a!xd%_f]f^!xd@c!xdYd!xdQ!w5$_!w5$^!w55`!v|+`!w53`!w5Ab!w5A!t62a!s}+a!t63a!t6Ac!t6>!xCMfQ2afd!xC]e!xC%cfafb!xC@g!xCYh!xCQ!vx-c!vg+d!vx3d!vxAf!vx?!sh%e!sy3e!syAg!sy<!wqMjQ2afh!wq]i!wq%gfeff!wq@k!wqYl!wqP30fg!vc3h!vcAj!vc=!sf%i!sfAk!sf:!wIMnQ2afl!wI]m!wI%kfifj!wI@o!wIYp!wISk!vPAn!vP:fV!#[zOnfmQ2RflO1Q2S!s,%T!s,%Ufl!#[z%g012mS37Q2Cfng0146S38!ti&!#wM%g015DS39g015cS3:!s8$6BS3;!vW$RfmO1O2!#u1$!s5+O7!y3$!s~+7ZS3<!s~'[Q39!s%$:O1O1S3=Q!sr&S!sr1S!sr98fS3>!sr-!se+T!se1T!se-g01:2S3?!sj';CS3@!sj%!v[&1SQ2U!sX$6!sV%<OS3A!sV$!sH$!sD'4!sD%=^S3B!sA23!sA%?AS3C!wmMofn!sg'<g01@]S3D!sK$!vk&!u~&!uF&!sQ'5!yx'!#9oPsQ2afq!|Y]r!|Y%pfnfo!|Y@t!|YYu!|YQ!y&$pQ!zq3!ys'!y/'Rfo!zb1o!yn3qQ!z]0!zP-p!zP1p!s`6!zK:!s`0T!s`0?!s`&!zA7p!zA&Q!z<%q!yy+p!z<&Q3B!s<2!#7p$!z2Nrfq!sb'<Q!z,-p!z,%!s,$!u$$!sL'!z,1!us+r!vU<q!vU1q!vU3r!vU<!s`0T!s`0?!s`&!vU7q!vU1r!v?+q!vU-!s<1!vUTsfr!sb'!vU0q!vU%!s,$!u$$!sL'5!}ZWwQ2afu!}Z]v!}Z%tfrfs!}Z@x!}ZYy!}ZVt!y?<s!y?1s!y?3u!y?<t!y?1t!y?3u!y?9t!y?1u!y%+t!y?-!s<1!y?Tvfu!sb'!y?0t!y?%!s,$!u$$!sL'5!|l7v!uq<u!uq1u!uq3v!uq9u!uq1v!u[+u!uq-!s<1!uqTwfv!sb'!uq0u!uq%!s,$!u$$!sL'5!|0U{Q2afy!|0]z!|0%xfvfw!|0@|!|0Y}!|0Vx!x[<w!x[1w!x[3y!x[9x!x[1y!xE+x!x[-!s<1!x[Tzfy!sb'!x[0x!x[%!s,$T!s,%!sL%5!{L0!u5$z!u59y!u51z!tw+y!u5-!s<1!u5T{fz!sb'!u50y!u5%!s,$T!s,%!sL%5!zhRp+01@Q2af}!zk]~!zk%|fzf{!zk?p+01A!znXp+01B!zqQ!x$$|!x$9{!x$1}!wj+|!x$-!s<1!x$T~f}!sb'!x$0|!x$%!s,$T!s,%!sL%5!z5-!te$~!tO+}!te-!s<1!teS!x]$f~!se'!th0}!th%!s,$T!s,%!sL%5!yhTDQ2a!wz$!yk\p+01C!yn$!yL%~!u0$!ytCE!yt\F!ytQA!{5'!wT'!tm%!wm+!us$!sB/A!wsZC!ve&!sk+!wy/!s:&Q2S!s0+T!s0+!sX+5!ym+!te$C!te/B!teZD!sp$!sk-!te3B!te+B!te+B!te+B!te%!yjPH!yj&F!yj`G!yj+Ep!v}'D!ymCI!ym\J!ymQ!wg$E!wg/D!wgZG!vI&!sk$E!wg6E!wg+E!wg+E!wg+E!wg&!tGUH!tL$!sm&F!tG6F!tG+F!tG+F!tG+FO1O5!y-PL!y-&J!y-`K!y-+Ip!v]'H!y-CM!y-\N!y-Q!wIQJ!u=$!vo&H!wI$1sg01B6S3!{\$JO1Q1s!sz&!s6+Q2~g01CTS3F!t1@!t#&IO1O8!vY$!si%!#f'%!wQ%!$\p'FO2S3GQ1F!#a{3p+01L!#oz@!yO1J!yO+J!yO+J!yO+J!yOTP!yO&N!yO`O!yO+M!v'+L!yOCQ!yO\R!yOM!sJ%f0Q!xc%L!xc2M!xc'Q!x^IL!x^'N!sd%!x^-MQ!xQ=O!#uMB!t`,N!t`RM!t`'O!sd%!t`-N!t`>P!#q}>!z11N!z1+N!z1+N!z1+N!z1TT!z1&R!z1`S!z1+Q!ut+P!z1CU!z1\V!z1U!xB,P!xBRP!xB'!wF$Q!xB/Q!xB>S!#wAA!tNLQ!tN'!xd$R!tN/R!tN>T!#t1<!yh1R!yh+R!yh+R!yh+R!yhTX!yh&V!yh`W!yh+U!ur+T!yhCY!yh\Z!#4sU!x0LS!x0'U!u<&!x0,U!x0>W!#y;A!w'%!sf=X!#y;:!xn1V!xn+V!xn+V!xn+V!xnT\!xn&Z!xn`[!xn+Y!v&$!uG$!xnC]!xn\^!#:cV!wH$X!wH>[!wHIY!wH+Y!wH+Y!wH+YO1O5g01Dm!v_C!$zS'ra!vl/,2HH!vV%1!$oz$F!sD$O2Q1t!sN&!$rq'lO1S3HO2S3IO2S3JO2S3K!sa-up,1SO2S3L!$dF$p,!$v]5!$hW'!$wo$3M!$g//3NO2S3OQ!t0%PO2S3Q!t0'wQ1u!#tH'!to$Q1U!#tY,TQ1[!$Tx,2S3RO2!sp$O2S3S!tw/!#j['!sm,!#jl&!s[0T!s[1>!s[3>!tJ1W!tJ-U!sm-V!sm12!sm3!$$J,2S3W!s^+X!s^1@!s^3!s7&!w&1xO1S3YO1S3ZO1S3[O1S3\!t[-]!s{/g01FOS3^!y@$!t%/!s8'Q1UQ2kg01G[S3_Q1Dg01H;Q2U!ua'!uc$`O1S3ag01I\!sA/S3bO2S3cO2S3d!tO+e!tL/K?S3f!tL-w!tL$!s8'!#f2$g01LJ!tA3gO2S3h!s{+iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3p!#5r%KQ3p!#4cOa!#4c%_!#4c_`!#4c'^p+01\p+01]!#4cBb!#4c[c!#NqP!v3$1sQ3QQ3o!v<Pe!v<&c!v<`d!v<+b!vK$!w>$!v<Cf!v<\g!v<Q!v3$1sQ3SQ3n!v<Pi!v<&g!v<`h!v<+!s'$d!w>$!v<Cj!v<\k!v<Q!v3$1sQ3TQ3m!v<Pm!v<&k!v<`l!v<+j!vK$!w>$!v<Cn!v<\o!v<Q!v3$1sQ3VQ3l!v<O21!v<&o!v<_20!v<+n!vK$!w>$!v<B22!v<[23!v<Q!v3$1sQ3XQ3k!v<P5!v<%23!v<`4!v<'22!vK$!w>$!v<C6!v<\7!v<Q!v3$1sQ3]Q3j!v<P9!v<&7!v<`8!v<+6!vK$!w>$!v<C:!v<\;!v<Q!v3$1sQ3eQ3i!v<P=!v<&;!v<`<!v<+:!vK$!w>$!v<C>!v<\?!v<QeQ3ig01Mip!#J8ctQ1uQ1G!#DL%GQ1FO2O2g01OD!t'i!sN'O2S3qQ1t!s6'Q1N!%CG$3rO2S3s!tC$Pc!tC]A!tC'g01R@S3tQ3G!#LZ71Q1cO1S3uO1S3vO2S3wO2S3x!tP$SZ!tPUUQ1g!s+$N!%A$$3y!%<3<!s%$2[O1S3zO1S3{O1S3|O1S3}!#MD0~O2O2S40Q1g!uT&S4!$t_$1U=S42!#iO'40O2S43!s-&!{S$42p,1Sg01VUS45O2S46!s=%!#Mi+3RO2S47!s='!#M9-S48!s='!#Ls&3UO2S49!s='!#LC/4:!s='!#Kz%g01W_S4;O2S4<!s?$!#K8'3cO2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4D!sz$4Q4C!~[PE!~[&C!~[W!w2%+02D!~[+Bp+02@p+02!%9#E!sf$f0O8S4E!#3#8F!#3#[G!#3#O!vW%1sQ46Q4B!v`PI!v`&G!v``H!v`+F!vo$!wb$!v`'!v<;J!v<\!%2&P!v3%1sQ47Q4A!v<PM!v<&K!v<`L!v<+J!vK$!w>$!v<CN!v<\!%/cP!v3%1sQ48Q4@!v<PQ!v<&O!v<`P!v<+N!vK$!w>$!v<CR!v<\!%-]P!v3%1sQ49Q4?!v<PU!v<&S!v<`T!v<+R!vK$!w>$!v<CV!v<\W!v<Q!v3$1sQ4:Q4>!v<PY!v<&W!v<`X!v<+V!vK$!w>$!v<CZ!v<\[!v<Q!v3$1sQ4<Q4=!v<P]!v<&[!v<`\!v<+Z!vK$!w>$!v<C^!v<\_!v<Q<Q4=!xp%!#<QA!uA$!%7J%1XmS4F!vA$O!#AT%ZKS4G!u3&!$y?$45!vM%!s=,!#A>/!sB4<!sB>!#AH,!sB4!#AM,!sB4!#fN&4;!x%&D!s%$t!#AS+f1O2S4H!#e|$f2!s5%IQ3dO2S4J!#jB$f2O2S4Kg01[_S4L!t,&bf4f3O4!w/%S4M!w8+000i284len'!wF$8i292P!s2%9!vL%]2S4N!tu+1hQ1a!w+%O2S4!%:i&1^IS4P!w+,!u4-f!u40QQ1tQ4IQ3hO2S4RQ!tZ1!tR%!tL/_lS4S!wX53!v\$S!vu5!s?1!#E,-3!#m[&!u/$T!sK&^!#h>-g!zJ'!zD'!s$5!}KPb!}K&`!}K`a!}K+_!uM$!u,$!}KCc!}K\!%#%P!|i%_!xc%!{5+`!|d9`!|d>`!|d>`!|d>`!|d>`!|d;4HQ4JQ4KQ!|0+e!|01U!zT>Q!{u+`Q1hQ!{j&Q!{e%`!{e/4QQ4RQ!ssBS!v853!s?0!{D9`!{D3!{9+a!{9S!vQ/a!x$9a!x$>a!x$>a!x$>a!x$>a!x$Mf!x$1V!x$Ha!x$5a!x$6V!x$Ea!x$;a!x$;a!x$<b!x$P!#49Of!#49%d!#49_e!#49'c!u@$!u'$!#49Bg!#49[!%-wP!yS+c!{&9d!{&>d!{&>d!{&>d!{&>d!{&Mi!{&1W!{&Hd!{&5d!{&6W!{&Ed!{&;d!{&;d!{&<e!{&Q!vO/e!wg>e!wg>e!wg>e!wg>e!wgMj!wg1X!wgHe!wg5e!wg6X!wgEe!wg;e!wg;e!wg<f!wgN!#3iOj!#3i%h!#3i_i!#3i'!#3x$!u%$!#3iBk!#3i[l!#3iXg!zi>h!zi>h!zi>h!zi>h!ziMm!zi1Y!ziHh!zi5h!zi6Y!ziEh!zi;h!zi;h!zi<i!ziO!vM/i!wI>i!wI>i!wI>i!wIMn!wI1Z!wIHi!wI5i!wI6Z!wIEi!wI;i!wI;i!wI<j!wIL!#32On!#32%l!#32_m!#32'k!u<$!u#$!#32Bo!#32Z30!#32Xk!zK>l!zK>l!zK>l!zKL31!zK1[!zKHl!zK5l!zK6[!zKEl!zK;l!zK;l!zK<m!zKM!vK/m!w'>m!w'>m!w'M2!w'1\!w'Hm!w'5m!w'6\!w'Em!w';m!w';m!w'<n!w'J!~NO32!~N%30!~N_31!~N+o!u:$!t}$!~NB33!~N\4!~NYo!z,=30!z,=30!z,M5!z,1]!z,G30!z,430!z,6]!z,D30!z,:!uU2!s?1!z,931!z,K!vI/1!ve>1!veM6!ve1^!veH1!ve51!ve6^!veE1!ve;1!ve;1!ve<2!veH!}jP6!}j&4!}j`5!}j'33!u8$!t{$!}jC7!}j\8!}jX33!yg>4!ygM9!yg1_!ygH4!yg54!yg6_!ygE4!yg;4!yg;4!yg<5!ygI!vG/5!vGM:!vG1`!vGH5!vG55!vG6`!vGE5!vG;5!vG;5!vG<6!vGF!}-P:!}-&8!}-`9!}-+7!u6$!ty$!}-C;!}-\<!}-Y7!yIM=!yI1a!yIH8!yI58!yI6a!yIE8!yI;8!yI;8!yI<9!yIFg01a!vD'9g01bhS4bg01cC!s;'!}4$g01d\!s83f1!s_-g<Q2qg01hYS4cg01icg01jmQ1<g01kSO2O1Q2tQ4cO1O3!vG$g01l!yZ%O1g01nG!s2&!tg%fIO3!u]%!yM+9g01ofS4d!%aA&!s%/=O1S4eO1S4fO1S4gO1S4hO1S4iO1S4jg021=S4kO5!sv-Q4kQ!sA$2TS4l!%0l&!sF+:Q4dQ4jQ!s\1:!s\%Q4lO!$mnO3?!}#&=!}#`>!}#+<!t\$p+03;!}#C@!}#\A!}#P!t?+<!vY8=!vY-p!|E%!&h=4!u[$!v9%!s_+?Q1UQ1!$H9$;O1S4mO2S4nQ4j!$Hd'5!sW<~O1S4oO2S4pQ4j!$lb,3}O1O2S4q!sc>!$Fk'k!$FR'2S4r!so11!&UR,18O1S4sO1S4t!sW,u!t1F2>O1S4vO1S4w!s^'x!t714wO1S4yO2S4z!sx@3[!sh'{!sh-3\O2S4|!ueGy!ue/}!ue82Q1bO1S4~O1O1S50O1S51O2S52!t/>e!sx$53!sx;2Q1OO1S54O1S55O1S56!tT&57!s}:3yO2S58!sx450!tg%9O2S5:!ukG1!tK$O1S5;!$L+%5<O2S5=!x]:5!&fw$5>!tq'?!t4=3|!sI%@!up=2EO1S5AO1S5BO1S5C!s}'D!s}=5B!sI%E!s}156O1S5FO2S5G!sc;|O2S5H!t]:!&e<+S5IO2S5J!uQ>Z!tR%K!sr;\O1S5L!ss%M!sR%N!uI>A!sI%O!su$N!&``0!s%Gn!zz+!s$:S5PO1S5Q!tR:!ug%R!xc:4~O1S5S!sr&2S5T!uA;jO2S5U!u<,22!tK%V!sW;uO2S5W!sW']O1S5X!zvG!&ho$DO1S5YO1S5ZO1S5[O1S5\!ts']!uD%g023gS5^Q5T!$VG0!&k+$5_O2S5`O2Q1qO2S5a!v@;!sz$b!{};!tN$c!w2'dO2S5e!x^>CO1S5fO2S5g!#<}$4DS5hQ5eg024bS5i!&qp%S5j!v+>:O1S5kO2S5l!|q;!&e|&2]!xx,!&tc%S5nO2S5o!tu>5O1S5pO2S5qQ4jQ5hQ5oQ!tk-r!vK;!}=$s!#5H=1!#5n$!s$,2S5t!st;9O2S5uQ4jp,1S!sK:4yO2S5v!tA-!v~%w!sV:3\O2S5x!x>:11Q1f!tl1y!zUF4sO1S5z!s[,!#:%-!#6W$|!#>\-!w2/\O1S5}O2S5~!vV>!tc160!%sx0!s$K!#CKO!%Y=%3B!#CK_!%Y='3A!up$p+03@!#CKB!%Y@[3F!#CKXAQ!#BA>BQ!#B-$!#Au3BQ!#AV$!#A'3BQ!#@^$!#@J3BQ!#@5$!#@%3BQ!#?b$!#?93BQ!#?%$!#>S3BQ!#>H$!#>/3BQ!#=]$!#=:3BQ!#=&$!#<T3BQ!#<D$!#<03BQ!#;}$!#;Z3BQ!#;J$!#:|3BQ!#:l$!#9i3BQ!#9^$!#9;3BQ!#90$!#8{3BQ!#8p$!#8h3BQ!#83$!#7[3BQ!#7P$!#7&3BQ5g!s?$j!s?5l!s?$o!s?5!#5R$r!s?5s!s?$t!s?5!#4Z9BQ!#4O$!#4C3BQ!#48$!#3k3BQ!#3I$!#3=0BQ!#3&$!~]\!t1/C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;<C!{;;C!{;;C!{;8C!{;`!#:pO!%fC%3F!#:p_!%fC'3E!u6$p+03D!#:pB!%fC[3J!#:pXE!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=;F!~=<F!~=;F!~=;F!~=8F!~=a!t//G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx<G!zx;G!zx;G!zx8G!zx^!#:5O!%sJ%3J!#:5_!%sJ'3I!u4$p+03H!#:5B!%sJ[3N!#:5XI!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z;J!}z<J!}z;J!}z;J!}z8J!}z_!t,/K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]<K!z];K!z];K!z]8K!z]\!#9WO!&#R%3N!#9W_!&#R'3M!u2$p+03L!#9WB!&#R[3R!#9WXM!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_;N!}_<N!}_;N!}_;N!}_8N!}_]!t'/O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB<O!zB;O!zB;O!zB8O!zBZ!#8yO!&2B%3R!#8y_!&2B'3Q!u0$p+03P!#8yB!&2B[3V!#8yXQ!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D;R!}D<R!}D;R!}D;R!}D8R!}D[!t%/S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#<S!z#;S!z#;S!z#8S!z#X!#8CO!&<u%3V!#8C_!&<u'3U!u-$p+03T!#8CB!&<u[3Z!#8CXU!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%;V!}%<V!}%;V!}%;V!}%8V!}%Y!t#/W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd<W!yd;W!yd;W!yd8W!ydV!#7eO!&Gl%3Z!#7e_!&Gl'3Y!u+$p+03X!#7eB!&Gl[3^!#7eXY!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f;Z!|f<Z!|f;Z!|f;Z!|f8Z!|fW!s}/[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI<[!yI;[!yI;[!yI8[!yIT!#7/O`!#7/%^!#7/__!#7/']!u&$p+03\!#7/Ba!#7/[b!#7/X]!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K;^!|K<^!|K;^!|K;^!|K8^!|KU!s{/_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-<_!y-;_!y-;_!y-8_!y-R!#6QOd!#6Q%b!#6Q_c!#6Q'!ss$_p+03`!#6QBe!#6Q[f!#6QXa!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0;b!|0<b!|0;b!|0;b!|08b!|0S!sy/c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk<c!xk;c!xk;c!xk8c!xkP!#5sOh!#5s%f!#5s_g!#5s'e!t~$p+03d!#5sBi!#5s[j!#5sXe!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m;f!{m<f!{m;f!{m;f!{m8f!{mQ!sw/g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP<g!xP;g!xP;g!xP8g!xPN!#5=Ol!#5=%j!#5=_k!#5='i!t|$p+03h!#5=Bm!#5=[n!#5=Xi!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R;j!{R<j!{R;j!{R;j!{R8j!{RO!su/k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5<k!x5;k!x5;k!x58k!x5L!#4_N40!#4_%n!#4__o!#4_'m!tz$p+03l!#4_A41!#4_Z42!#4_Xm!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7;n!{7<n!{7;n!{7;n!{78n!{7M!ss/o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr<o!wr;o!wr;o!wr8o!wrJ!#4%O4!#4%$42!#4%^43!#4%&41!tx$p+040!#4%B5!#4%[6!#4%W41!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt:42!zt;42!zt:42!zt:42!zt742!ztK!sq/3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW<3!wW;3!wW;3!wW83!wWH!#3KO8!#3K%6!#3K_7!#3K'5!tv$p+044!#3KB9!#3K[:!#3KX5!zY;6!zY;6!zY;6!zY;6!zY;6!zY;6!zY;6!zY;6!zY;6!zY;6!zY<6!zY;6!zY;6!zY86!zYI!so/7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<<7!w<;7!w<;7!w<87!w<F!~mP<!~m&:!~m`;!~m+9!tt$p+048!~mC=!~m\>!~mY9!z>;:!z>;:!z>;:!z>;:!z>;:!z>;:!z>;:!z>;:!z>;:!z><:!z>;:!z>;:!z>8:!z>G!sm/;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy<;!vy;;!vy;;!vy8;!vyD!~7P@!~7&>!~7`?!~7+=!tr$p+04<!~7C!+@X[4B!~7Y=!y{;>!y{;>!y{;>!y{;>!y{;>!y{;>!y{;>!y{;>!y{<>!y{;>!y{;>!y{8>!y{E!sk/?!v^;?!v^;?!v^;?!v^;?!v^;?!v^;?!v^;?!v^<?!v^;?!v^;?!v^8?!v^B!}YP!%i{%4!%i{_4!%i{'4A!tp$p+04!%i{B4!%i{[4!%i{X4A!y`;!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF;4!%eF:4!%eF:4!%eF74!%eFB!si0!%`N:4!%`N:4!%`N:4!%`N:4!%`N:4!%`N:4!%`N;4!%`N:4!%`N:4!%`N74!%`N@!|{P!%`-%4!%`-_4!%`-'4E!tn$p+04!%`-B4!%`-[4!%`-X4E!yE;!%[V:4!%[V:4!%[V:4!%[V:4!%[V:4!%[V;4!%[V:4!%[V:4!%[V74!%[V@!sg0!%V^:4!%V^:4!%V^:4!%V^:4!%V^:4!%V^;4!%V^:4!%V^:4!%V^74!%V^>!|EP!%V>%4!%V>_4!%V>'4I!tl$p+04!%V>B4!%V>[4!%V>X4I!y&;!%Qf:4!%Qf:4!%Qf:4!%Qf:4!%Qf;4!%Qf:4!%Qf:4!%Qf74!%Qf>!se0!%Ln:4!%Ln:4!%Ln:4!%Ln:4!%Ln;4!%Ln:4!%Ln:4!%Ln74!%Ln<!{gP!%LN%4!%LN_4!%LN'4M!tj$p+04!%LNB4!%LN[4!%LNX4M!xg;!%Gv:4!%Gv:4!%Gv:4!%Gv;4!%Gv:4!%Gv:4!%Gv74!%Gv<!sc0!%B~:4!%B~:4!%B~:4!%B~;4!%B~:4!%B~:4!%B~74!%B~:!{1P!%B^%4!%B^_4!%B^'4Q!th$p+04!%B^B4!%B^[4!%B^X4Q!xL;!%>-:4!%>-:4!%>-;4!%>-:4!%>-:4!%>-74!%>-:!sa0!%96:4!%96:4!%96;4!%96:4!%96:4!%9674!%968!zSP!%8n%4!%8n_4!%8n'4U!tf$p+04!%8nB4!%8n[4!%8nX4U!x1;!%4>:4!%4>;4!%4>:4!%4>:4!%4>74!%4>8!s_0!%/F:4!%/F;4!%/F:4!%/F:4!%/F74!%/F6!yuP!%-~%4!%-~_4!%-~'4Y!td$p+04!%-~B4!%-~[4!%-~X4Y!wn;!%&N;4!%&N:4!%&N:4!%&N74!%&N6!s]0!$}V;4!$}V:4!$}V:4!$}V74!$}V4!y?P!$}6%4!$}6_4!$}6'4]!tb$p+04!$}6B4!$}6[4!$}6X4]!wS<!$x^:4!$x^:4!$x^74!$x^4!s[0!$se:4!$se:4!$se74!$se2!x`P!$sE%4!$sE_4!$sE'4!ss$_p+04!$sEB4!$sE[4!$sEX4a!w7;!$nl:4!$nl74!$nl2!sY0!$is:4!$is74!$is0!x%P!$iS%4!$iS_4!$iS'4e!t^$p+04!$iSB4!$iS[4!$iSX4e!vt;!$dz74!$dz0!sW0!$`%74!$`%-!wKP!$_a%4!$_a_4!$_a'4i!t\$p+04!$_aB4!$_a[4!$_aX4i!vY8!$[0-g025@!ud'g026!+=OT!v2%!+@>$O!+f=$DQ1{p,1S!&i<$61Q1uO3g0285!sk&3HWF!xU%1tQ1NQ20O1S62!+b{-Q1t!s5,Q26O2O2g029J!si:13O!-5$-!-V]$!-RB+}O2S63!si$:_!si8uQ3b!s]%3b!&iU%5kO2S64O2S65!sa$<3!v=^Q3:!,[,'1Qg02=QS66g02=mS67g02>XS68!sL-!t\%1u!uU'O2S69g02?0S6:!ys&68Q2kQ1wg02?US6;Q3:Q1ug02@7S6<!wQ$uO2S6=!tI,!vJ&!sD&!t%,>O<Q2tg02@QS6?O1g02A=S6@Q!s3']S6AQ1D!s3$B;S6B!s3+YS6Cg02C=S6D!s;'ChS6Eg02DGS6FQ6Fg02DgS6Gg02EGS6HQ1Dg02F2S6I!tu,Jg02FUS6KQ!s<&!tm,LO4g02G<S6MO7g02G\Q!t;&Q6GO2S6Ng02H>f0f2Q6<Q2og02I0S6OO2S6PQ1K!s9&Pf0f2O2Q6OO3dg02J!vD&f1O3O4S6Qi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q69f0i2=7__arith!s<$=O4i2>7liafas!sO%>Q1QQ66Q67Q68!,`~+9Q4jO1S6R!x\&!wd&1N!+F^$6SO2S6TQ!x_4Q6;!xA5>Q6RQ6S!xJ&6SO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q6C!vg,EQ!wr$Q6GQ!wh$Q6LQ!wS+!sv$4Q6MO7Q6NQ6Q!v@%!v4%!v''Tf0!ux'!um%O@g02J[g02KhS6Ug02LDS6V!w;$DO2S6WQ3:g02LdQ40!|a%2sp!|f1O6S6Xg02N=S6Y!s`%!{~$uO4S6ZO4Q6UQ6W!v-+6XQ6ZO4O2Q41Q!+G+Y5!'DI%5!'DI_5!'DI'53p+051p+05!'DIB5!'DI[5!'DIQ!+F`[5!'=W%5!'=W_5!'=W'57!vK$!w>$!v<C!'=W[5!'=WQ!+F`[5>!v<&<!v<`=!v<+;!vK$!w>$!v<C?!v<\@!v<Q!+F`[5B!v<&@!v<`A!v<+?!vK$!w>$!v<CC!v<\D!v<Q!+F`[5F!v<&D!v<`E!v<+!un$A!w>$!v<CG!v<\H!v<Q!+F`[5J!v<&H!v<`I!v<+G!vK$!w>$!v<CK!v<\L!v<Q!+F`[5N!v<&L!v<`M!v<+K!vK$!w>$!v<CO!v<\P!v<Q!+F`%5FQ1J!t|$O!+<F/5N!''p3!-p112Q5!,/z/!s$,S6[Q4oO4!ssH!-rO33zO1S6\!sq']!t+5^!s,%_Q62O4!xGPS!xG&Q!xG`R!xG+P!uS$!w~$!xGCT!xG\U!xGQ!w:'PQ!wM4QQ!vS&p+05;!-2rI!um+S!ur$!,8=$5QO!,8=%!s0%T!s0+U!s0&!-h$$37!tI&S!'Rr+1!-'29!t,$O!,oY,!s8,!,xf,!ss&!,yK8!si4S!si>!,q+8!si4T!si3?!si,!'W7%!vQ&1S!uu&R!,j#/!sR$!sI$!sE-!z6$3B!sB83!sB$C!wcP!tt$!tN/!,[f15!,GH'5!,GH'5!,GH'!sX$!$#B[5!#wm%5!#wm_5!#wm'5!ta$!tz$!#wmB5!#wm[5!#wmP!yO+U!{/IT!{/4T!zD6V!{/?U!{/4U!si9!{/=U!{/4U!{/6V!{/<U!{/4V!zk/U!{/1!sB4!{/WW!t`%!sk,!{/3U!{/+U!{/+U!{/+UO!-3z:!t'$!w6?V!w64V!w66W!w6?V!w64V!w66W!w6<V!w64W!vr/V!w61!sB4!w6WX!t`%!sk,!w63!,Mq'5!,Mq'5!,Mq'!sX$!$++Y5!#}5%5!#}5_5!#}5'5Yp!yV'!#}5B5!#}5[5^!#3=XY!z8?X!z84X!z86Z!z8?Y!z84Y!z86Z!z8<Y!z84Z!yt/Y!z81!sB4!z8W[!t`%!sk,!z83!,Pa'5!,Pa'5!,Pa'!sX$5!~F:[!vI?Z!vI4Z!vI6[!vI<Z!vI4[!v,/Z!vI1!sB4!vIW\!t`%!sk,!vI3Z!vI+Z!vI+Z!vI+ZO1!$/hX5!$%O%5!$%O_5!$%O'5]p!xg'!$%OB5!$%O[5b!}YY]!yK?\!yK4\!yK6^!yK<]!yK4^!y//]!yK1!sB4!yKW_!t`%!sk,!yK3]!yK+]!yK+]!yK+]O!-6t6!t#$!u\<^!u\4_!u@/^!u\1!sB4!u\W`!t`%!sk,!u\3^!u\+^!u\+^!u\+^O!-7CW5!$+n%5!$+n_5!$+n'5!ss$!wx$!$+nB5!$+n[5!$+nP!x^+a!x^<`!x^4b!xB/a!x^1!sB4!x^Wc!w<&!sk+!x^3a!x^+a!x^+a!x^+aO!-7y4!s}%!tj-b!u-1!sB4!u-Wd!sp$!sk-!u-3b!u-+b!u-+b!u-+bO!-8?U5!$/Q%5!$/Q_5!$/Q'5ep!wH'!$/QB5!$/Q[5!$/QP!x0+e!wl/d!x01f!sB/e!x0Zg!vh&!sk+!x03e!x0+e!x0+e!x0+eO!-8B25g!te/f!teZh!sp$!sk-!te3f!te+f!te+f!te+fO!-8BS5!$1s%5!$1s_5!$1s'5ip!v}'!$1sB5!$1s[5!$1sP!wg%i!wg/h!wgZk!vI&!sk$i!wg6i!wg+i!wg+i!wg+iO!-8BQ!tG+l!tL$!sm&j!tG6j!tG+j!tG+j!tG+j!,v4R6!%b}%5!%b}_5!%b}'5mp!v]'!%b}B6!%b}[6!%b}P!wIRn!u=$!vo&l!-8B%!-2X$5nO1!-0v-!s6&!,}$@!t#$!su&m!,}$%5o!sd%!zZ%0!wG%!,MZ$!,wv560!-8'M!tb$!y8%n!y8+n!y8+n!y8T!%\4%6!%\4_6!%\4'61!uv'6!%\4B6!%\4[6!%\4M!sJ%f!-8'%60!xQ161!xQQ60!xQ&62!sd%!xQ,61!xQ>3!xQN!tb$!xQ$!s0%T!s0+U!s0&O5g02N]!t#$Q4bg02P;S6`!s6$g02QIg02RTS6aO1g02SnQ6!#Cb$!sI,U9S6b!s=$Q1UQ!s1'5fO2O3f2O3O2!#ND'63Q6_!#e036!#N9%g02VGS6cO2S6dO7Q!/M@2!/kK;40O6S6e!yv1Q2Pp+064!tE$p+05a!yX%!/E]0!sI%!s~'+063!/Ec,!sC,!s?$!{3$2|!s3%!xY%}!sL-p!sL/~Q!t^++064!xJ/!sx$!/&H,!s:$!+D&2!xd46!xd@!s$'!uW95!uW/4!uW25!uW'4!uW/4!uW25!se,!uW75!uC/5!uW65!uWD7!uWF!#4<O!$6<%6!$6<_6!$6<'67!uR%+06!$6<B6!$6<[6!$6<P!xY57!xY/6!xY28!xY'7!xY/7!xY28!se'7!xY88!xE/8!xY68!xYD:!xYG!u//9!u/'8!u//8!u/29!u/'8!u/89!ts/9!u/69!u/D;!u/D!z`P!$:`%6!$:`_6!$:`'6;!uP%+06!$:`B6!$:`[6!$:`P!x1+;!x1':!x1/;!x12<!x1';!x18<!wu/<!x16<!x1D>!x1Df1!u+,=!u+'<!#Q#%!#:g&>Q5eQ2OQ3=Q1N!$-f/!+J3'1O1S6f!#b4&8!su$!#lg46>!+5R11Q!+<G'6gO2S6h!t6&!sr'g02WiS6i!sw=5o!sY&2?!tM'@!tMN!+;w&6jO2S6k!sr2g02YOS6l!swK!$1v0!+HF&O1S6!02l&2S6n!vj,2]O1S6o!t;+[5S6p!u4M!s|/q!vX'!st,\YS6r!u1N!s%$!-=u/2S6s!#gi%1|!s~+^=S6t!s~S!t+&u!t+-!t0&uQ2OQ4f!xb/__S6v!t0/!w8K>!t,5w!#Bb4!t7,a=S6x!t7-!#7<-!#57QC!#57%A!#57_B!#57'!{+$>p+06?!#57BD!#57[E!#mwW6@!~p,!~T2?!y%6AQ!~64Q!~1%@!sT8!~1;!sT9!}k4Q!}f%!sT:n!|62Q!}#%!sT:!|d3Q!|_%!sT:!|:3Q!|5%!sT:!{^3Q!{Y%@!{Y3AQ!{&>Q!z}%@!z}8!t?/B!wK<A!tm6B!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:A!wK3B!wKFA!wK5!#3HOG!#3H%E!#3H_F!#3H'D!u/$p+06C!#3HBH!#3H[I!#3HXD!zM<C!wo6E!zM<D!sT8!zM;!sT:!zM:!sT:!zM:!sT:!zM:!sT:!zM:D!zM3E!zMFD!zM6!t=/F!vs<E!tk6F!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:E!vs3F!vsFE!vs3!~@PK!~@&I!~@`J!~@+H!u,$p+06G!~@CL!~@\M!~@YH!yu<G!wm6I!yu<H!sT9!yu:!sT:!yu:!sT:!yu:!sT:!yu:H!yu3I!yuFH!yu3f9Q1U!vS$!0S%$6y!$rT%1D!$q>2g02b\S6zQ1Df1O2S6{Q!$vP+c:S6|!$qM6g02c^S6}!$qi8!$r$?Jg02dBS6~g02diS70Q1DQ13O2S71!$r5%S72!skA71!$rm+1zO2S73!sa+4O7Q34Q6FO1Q!toYQ!tj$eLS75!t;'!t8%XO2S76O3S77!$t/'!tu@7!$td,f!$td'O7O8!$th:i2?4__x1!|&$?S78!tG$sQ!0WT'!ud$9!$~n-1Uf1!tj&!0XS%7:!t=%2!}4-?S7;f0!yh$p+06@O2!$uv$i2@;!$xn%_de!$yR$@O2!~a,JQ1UQ5eQ1TQ2OQ6yO2O2!}#$!}R%8!sy$O1Q6yO3O5g02eoS7<!sX$!z1:Q!yz,Q!yu9!x#;!y-D!ww13NO2S7=O3S7>!xC%gVS7?!wU$!x@%[O2S7@Q10Q1lO1O3S7A!y_+BO7S7C!ybe!td35dO2S7DO3S7E!t;+F!uOBEQ6KQ!tk+!yX?!yP%!yM-tQ1Uf0!v'&G!-k9$7HO2S7I!y[2!th%JO2S7K!y^$J!-eN%!y^/f!${d$+04[!yZ'!yK+1!%0D%Q5j!%-:%4mO2S7LO2S7MQ1aQ1aQ7LQ5eO2!#5'&O2O3Q7<Q5o!yG_!woxnO2S7NO3S7O!wo+P!woBO!woV!wO5!tH$QO2S7R!wO$Q!wO@\!wO>rQ!wD%S!wD-o!wD1g02h9S7T!sY&1U!s+${p+06K!sd&U!%4%$7V!+rK+!s8$!sY$KQ1Df0!s[$ap+06L!t',S7W!s`&XO3i2A1z!ul$AS7Yg02hUS7Z!tD%!t;%!sQ%[!s|+!t]%f0!tD37XO3!so%Q!sg'!#;7%K!sQ4Y!%3%&!tm'K!tm,!t?&\O2!uo&7[!sf2g02i3S7]!t&0Q1}O3O6Q7Vg02iZ!s{&|Q4m!{%&!%-jC!za\!#4f%|O2S7^!#9{H^!s^,4m!#9{,!%/c;!zJ,!t5$_!s4$|!sc%2!%/~&!s+$>O4O6!vY'U!vY2S7`Q7]!s>-!vU'!xI%7`Q7\!z;$k4S7aQ7WQ2<!v^K!vGC!#<d&2<O2S7b!%2MB!%:>$2<!uU43!v',7X!#<K%X!0l[%!z9$=Q!#it$MO1!s3$KQ1=f0Q1S!{:&N!|O&cO1O3i2B1b!zv$Bg02k[!s_$!sO&M!sO&d!{8&7d!{l,7cf0!{W+!{4%7d!zr%7d!s^$g02li!sm'!vcIg02mJS7e!zHU!#<0$7@Q1<O3S7fg02mnS7gQ6J!ys'6!w1=!uH%LQ1uO3S7hg02nUS7i!#50$!wE3O6O3!#Jo%QQ2sO2p+06F!yZ&=!s@+!0yM%Q7dO1!yi$o2!~N,N!~N4jQ4o!vR$oTS7k!xC$!s9%Q1tQ4oQ7jO2g0308S7l!sA'O3Q7l!s{,O!s{2!se%2oQ!sv%!sN+P!tK4m!t80m!#OrQ!$mA%6!$mA_6Wf0g030US7ng032<S7op+06Ug033cS7pQ!#C`'UO1!#6X%S!#E:%qg035;S7rQ1U!#D3/UO1Q7qO3!#9Q,1O4O2Q!sv&@!sK'2oQ1Df3!#L1&c!vL,T!vL4sO3S7t!sQ-UQ4og036RS7uQ7sQ5!tc$vO2S7wO3n010!s#$20000S7xQ!tv0!tQ+7x!tv5!#Rh@!$p7[6!$p7N1!yS0Q!v,4y!zx&372S7z!sP,R!sP4{!#y-$1!0z]+Q6cQ7{O3S7|!#4x%|Q1N!,Ai$7}O2O2f<!wZ6S!t%4~O3S80!#3l$p-!#N~$!#Pf538TS81!su$!#4$$f1Q!s612!s6'zQ1Df2O2S82f2!sE'O4O4S83O4S84!#JNz!#PV,7}O2S85!#Co&86!#PV-!tDP!#:<@!%J/'2!s%O1!s%Q!1&,$!s$_S87O2S88Q6~g0392S89!vD$!x]%bO2S8:!#GW%!uI&gO2S8;!s:03yO2S8<!s4'~O2O3O3S8=O3S8>!w1+?g039US8@!vV7f4O6S8AO7S8B!#IZB!x^O2?!#T?/!#HvBi2C4__x!}a%Ci2D4__p!#TU$DS8C!{n,!#T[,!yi%DO!#T[&87Q1af2Q40O!{S$Ef3O2S8F!}_+!{j%GQ1wf2!to%!#Ih+!#In'!s+$C!s+$DS8Hf0Q3x!#8-$!}s5U!}s38IO3S8Jf2p+04IO5!#<],!#UL/UQ1UQ5o!#UL%80!#UL1@p+06TO1Q80O3O5p+06GQ7t!#?`%8CQ!tfBV!tf4KO3S8Lf3p+04J!tf4!#4x1!#7o,tO3S8M!#5#$8M!#By&8J!t@$<Q1Df0O2S8N!#Km'8LO3g03:9S8Og03:ZS8Pg03;hS8Q!#8:&g03=4S8Rp+06[g03>>S8S!tG$qQ1Dp,1S!s0%Q1h!s9'!-tw%!s4%!#=7$!sH%{p+06W!#Cd$8T!s<&!#;~-X!#<Q'V!#<Q$8U!0|e$1Df1!sV1@!sV&f1O3Q2t!#5}$3!s$1g03>[S8V!s0$?hS8Wg03A1S8XO4S8YO3S8Zg03B;S8[g03CIS8\Q39!s%i6RO1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uQ5fQ4jg03DWS8vQ4mg03EeS8wg03G3S8xQ8\Q!sW%yg03HAS8zQ5dO1O2S8{Q8z!#L1'1S8|!}[%}O4S8~Q2qQ!y>$IOS90Q2vg03J]S91Q8}Q8xg03KOS92Q!vj+!t`$93O1S94O1S9!1?w$S96Q8z!#8M,W!#6l%97!tS$98O4S99!t<%Q8[Q8uQ51Q4jQ8{O4S9:!s@+g03L]S9;Q8x!s%$yQ96O2!t'1!#9-&!,PF$!#8$'9<!}-$5_O2S9=Q1q!u%$:O1!sd$uO1O4S9>!t8&!uc'Mk!sD'!sL/?!tx-!tS%2Q8xQ95!sK$!$}-$!un%@O2S9AQ5dQ3=!vD,!v:%BO1S9CO1S9DO4S9E!tI,6Og03N]S9F!uP'mO1S9GO1S9HQ8vQ1|!tG$\Q!sk%IQ!w}&9JO4S9K!u;/Q91!sk'!#;v1!%AC1!v[/2!sJ1!s%I5PO1!s$cS9LO1S9MQ!u@%N!z?+OOS9Og03P]S9PQ!xo%9JQ8zQ6_!xF-QQ1q!ub'p!sw%RO3S9SQ9PQ!wO%6gO3S9TO2S9U!x6,!s`%!y$6V!vk'!xc'9O!sr$J!$Q$&1Q6^O1S9WO1S9XO3S9YQ!t,%Z!t,-!sU$!t,+!xw$!xj%[O1S9\O4S9]!w}94vO1S9!t1$_Q!sP%`!tY08uQ5kQ5}O3S9a!tI&b!|Z1p!|Z$vQ4mQ8w!zr&8zQ5nO1S9cO2S9d!yY+eO4S9f!tZ39eQ92Q9\!{>&gO4S9h!t31kQ4jQ9dO4S9i!vJ1!}e/gO2S9jQ!tD%k!w}&lQ1qQ!wp%m!u8&n!v[-l!wb:o!wb:jQ5nQ6jO3S9p!su&q!su-!sE$!}F+!wH%rO1S9sO4S9tQ2tQ8PO1O3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9{O3S9|O3S9!wC$~O3S:0O3S:1O3S:2O3S:3O3S:4O3S:5O3S:6O3S:7O3S:8O3S:9O3S::O3S:;g03QiS:<!#<{&!&FV'Q7Mp+02<!#`_+!#h5'1TQ1jQ2k!%hT$:=!x/$:>!s,%?O8Q2XQ6@!0{`$:@Q:@Q1!1&f$?Q:!s:$Ag03S=S:B!tD&ZQ1SQ1Ug03TCS:CQ!#>J$\Q!#>ERWQ!#>E-XQ7LO2Q!#>B4Y!#>B'W!#>B$:DO3S:E!sQ%f!sY2@!sY&f!vw$F!#>H:Q8VO3Q8WQ8XO4S:GQ8uO2S:H!$\$$1Q4jO4g03UMS:IQ:@f0O2S:JO!%uS%g03UoS:Kf0O1Q:CQ:GQ8}O2O3O2i2E2bspB012EO2eQ!#Ao+Q8YQ8~O4eQ8O!y{$ZQ99Q::!#P;'!s%2Q!#GZ%!#PP$qQ6?g03VlS:Lg03WXS:M!tX%XAS:N!s1&jS:OQ1D!,[},:Pg03YKS:QQ1DQ4gO2S:RO3S:SQ!sg$Q!s?&fO2S:TQ!s{'Z4S:U!s1&]S:V!tR$OO2S:W!sX&!|x&O2S:XO3S:Y!s>':O2S:ZO3S:[O3S:\O3g03[FS:]O2S:^!uA%Q:^!#Rt&!wU$!#_o&!#RS$!s+/!#Ro&4!#Ri%4O2S:_O4S:`!#Rn-S:a!#SJ34!#SJ/3O2S:bf4!sZ/cO4O!#SGD!#MM?!wn%2!w6+dQ7gQ!#Ow$!#O}%f!#pK&!sQ$2EO2S:eQ7D!uo%LO!#}6&!#SYAg03\2S:f!#SuN!#PE96O6S:g!#x~F:eQ7=O3S:h!#k$,qO2S:i!#jK,!tKP7O6S:j!tKA!t=%!#d{+0!$Kn$3S:k!#QN+!#W&C!vJh8O6S:l!vJG8>Q8!vJ$mQ6~Q!v?+S:n!vBT9O6S:o!vBB!t5%!v/'S:p!v2G!tV;?!tY;:O6S:q!t#]!s|9;O6S:rQ!$,h0!w%Dg03\VS:s!s7$1!y60!}8'!y;$tO3S:u!zm&97O2O3!vJ$d!yS'8!s$'!#X#@!#Ww&F4__x!#m{$Fi2G4__x4!s4$G!#X3$i2H4__p!#XO$Hi2I4__p!sV%Ii2J4__p!sV%Ji2K4__p5!s4$Ki2L4__p6!s4$LS:v!#8TA!#TV$1!#zM+1Uf3Q5dO2O!#zT13]9S:wQ1sf!1S4$Uf4!$$t$:x!}v&yO2Q1sf6Q1tQ:xQ3w!#eM$S:zQ!s_%8!s_%Q1af4!/Fs$:{!s-&|!sj$!sg%9!sg$|!sg-}!#Zq/5!sZ&~O2S;0f;O2S;1Q1sf=Q1wf4!$1+$;!ss$!t=%Tf5Q1\O2S;3!x&$f6!#[03!s+5!#[B0F!s+$G!#[N$!s+$H!s+$I!s+$J!s+$K!s+$LS;4f0!#Y7$!#V?$2S;5Q3xQ1tQ3tQ43O2S;6!#YX%!s4%7!sB%p,1SO2S;8Q3!$rz%2sp!#Bf$6Xf?p!&vJ&Ip!&dL%6OO?!#ZZ-!vW$CQ8YQ98O2!s1&8}O2!#>v499!#>v0:Q:9Q!#D5-!&lN%Q5ep+02@!#v#%5e!yL+Q5e!#v#+S;9!$,#H!$0FA7gQ!$0v'!$0BE!$$E$Uf0!$/t$;:Q;:O3!x+%!$'8$O1!v?/S;;Q1{Q5eQ:>O2S;<g03]SS;=!s9%!$/:~GQ!$3=If!$-LKS;>!s^$IQ1sQ!$2c'7LO!$9C2;!$-=,iO2S;@!#a$/3O6!#I'$!#H{-:AQ!#Hn2Q:HQ51!#FL'Q!#F=+Q!#F80{!#F8$!#F2:9:!z:1>Q:8g03^6S;!%:~%6!18N%N!}v$!$aD%Tp!#`D$\O2O2Q9<O2p+03f!#p%/!$:[n!#9_93O6S;B!#9\,72!#8DGDS;!#i/'sQ2=f1!#4P%uf1O2S;D!#4%3DS;Ef0Q3P!x&,3!{41F!$'Il7=!$'>H3N!$'>2S;G!#K81!#9S%!td3!#s`D!#B>QA!|_B>!#Am0;H!#AmS5O6S;I!t5H!#Am';J!#Am`:gO7S;K!#@TI>!#FV24vO1O3S;L!#@%,!#?{F!zc%!#?W$!#?O$S;M!xA3!#=_$!zv$7G!#>6$;N!#=M$3!s;&3wO2S;O!#=d%Q8Ef5!#<y&f2!#>q$;P!#VH%9^O2S;Q!#q/B!#<_-S;Rf0Q3xQ!#;m%!&=N$S!#;c'MO7!|21S!#|&2!#R[,_RS;TQ:ZQ:L!#Qs&Z!#Qv&eO2S;UO3Q:]O2O2S;V!#Pw&LQ:[!s<$!#Q#>2!#PK33!s6&:bf3!#PA,;WO4O4S;X!#4XY8?Q;IO7S;Y!#|0wJ!#Ff/S;Z!#JbAdQ6KQ!$OH+;[O7S;\!$Cv_71!$Cv,!$C|&!#I&$:dQ:tO3S;]O3S;^!#Ho&<O2S;_O3S;`!#5+'!t0?;`!u+$>O!#zAL!|C-F!#8-&a!y{0!#ya$!#yW&!#El$bO2S;c!#FM$f2!#:|$f2Q1Tf3!#Ey%dO2S;e!u9&f!#vi$;fQ;PO!#z>BF!#9'&g!#x\+p+06X!|-'!#Da%6!|-/O:!#>7GCQ:GQ9=O!-;n$!$X'+!#>D>!#d_%2O3S;h!#>L=>!#>L0?Q:7Q6=!sy'!#FB$!sr'S;iQ;iO3!sk4?O4eS;j!sn-EQ:6g03`>S;k!wX$=!uC$S!$S$/8U!~:%l!#?O/Q8U!#?M%S;m!#E1%n!#d7&=!wE%Q!#Hz$!$Lv,!#;86!~j,!~O-p!#G5I!{Q%E!{Q&!$&#%OO2S;q!#YC&dQ76O3S;rO3O3S;sQ7g!|79;rQ;qO3O3Q7DO3S;t!#H3G!{K%S;uQ!#P=,Q1UQ;:!v_&7:!vE%v!{2&0Q1TQ7:!tv$O2!vZ&w!#Hb&!zl%S;x!$X'$!zX$!$L}18!$>l&SQ;lO1!s-$nO1O3Q7T!x2'!x/-:D!tN%y!$CY$!{2>\f1Q3=!zo&S;z!zr1!#gF-[!#gF'YQ1X!{#%{!#FO-!s-$Bg03`[S;|!|:+;yQ3=Q:EQ:Ef?!#MG%:E!vV,!t2/Z!t2+X!#hR$;}O3S;~!$Dj3:EO2Q1{!so$!#kD03=O1S<!$-\$<1O2Q;!tK$<1!$Zj~!$Zj:1Q6KQ!$I2'S<2O7S<3!$2ah!#Z4/9O1O3S<4!#7Q'S<5!#M?C<!}W%!$2K+2<O2S<7O2S<8Q1sQ;DQ1wf!&`B$!#MS1<9f0Q;!$J>$!zj2!#MO$!zP%!#3C+:D!#Kj&5dO2O1f0O6i2M1H!s\$M!#6nMA!sj+!zx,!#6i69D!#N/AE!#6a0KQ:5!#AL:!#AA+;U!#l?/3=O2S<:Q:ZO3S<;!#AO%S<!&[3'O3S<=!#5Q1!$?3<!#A,%<>!#jKf!-O6%2S<?!$9&+4oO2S<@!zQ+A!#AVC!zIB7gQ<?!su+B!suC!#Bo-!#@mD!#@H%GO2S<C!#b4/!#?nR!#`r0wf1!v$&!#`|'f2O3S<E!#_;+:{O2S<Ff5O2S<GQ1tf3!tX$!#^WKD!$96,!$9,'Y!$9,2<H!$V|%!#wF$Y!$6e$<I!$W12<Jf7f=!#IC%S<K!}&/!#]y,JO2S<L!s4'H!#]|7K!{_1NQ:4!{_6!zu-!zNE!y^E!y1z!vK$M!y1m<DQ<EQ!x^+L!x^OQ!w\5!wQ,M!wQ8N!wQ1UQ:3g03akS<NQ:wQ1tQ3Og03cPS<OO2Q1tg03dmS<P!#>c$O2S<Qg03fJS<R!sW'WQ!sR&Q<P!%Fi'!sR%S!&e^2!sY%1UQ5^!zB%!zH,[!zH&T!zH4UQ6_O2S<VQ5`O2S<WQ9RO2!#8>0!#=]$Z!#=]$<X!#Dh&<Y!#A4$<Z!#hX'<YQ6gO2S<[!s4$W!#ik%!&KQ$!&dF0!t|>_!t|&\!t|4]!t|&^!t|&_!t|<^!t|&`!t|+a!t|&b!t|,a!t|&c!s4$_!t|0!&c-0!t|>c!t|&d!$#%,<e!u#&f!u#&g!u#&h!u#<b!u#&i!u#+j!u#&k!u#,j!u#&l!s4$h!u#0!&aq0!u#>g!u#&m!u#/n!u#&o!u#&p!u#&q!u#<f!u#&r!u#+s!u#&t!u#,s!u#&u!s4$q!u#0!&`\0!u#>k!u#&v!u#/w!u#&x!u#&y!u#&z!u#<j!u#&{!u#+|!u#&}!u#,|!u#&~!s4$z!u#0!&_G0!u#>o!u#%=!$m@,S=!&{v%=2!u#%=3!u#%=4!u#<n!u#%=5!u#'=6!u#%=7!u#+=6!u#%=8!s4$4!u#0:Q4>g03h0S=9!tr272!tr&:!tr/;!tr&<!tr$Q1jO2!%SS&DQ1j!$dT$==O1S=>!#MB+!s}/3!s}&?!s}/@!s}&A!uq&B!sV$TQ1jQ5^Q=B!t7$O2Q1{!s3,!$]9&Q7a!s;'!&}O&jO2S=CQ!$m/+{!tT34!tT&!$1M-=E!tT&F!tT&G!sp&H!t$%=H!tH&!tF%g03hQS=IQ!sN&!tK$!ux$2S=J!tK$!s7%!tK45!tK&!$r[,S=L!tK&M!tK&N!tK&!#8+%=O!t$$!tK-i8S=PQ!sN&Q=!#V,&!z'476!t=&Q!t=/R!t=$!t:&!'+a$!x'$!t,,^S=TQ!sA'!t,+!uD57!t,&!$p^,S=V!uD&W!t0&X!sm&X!w|+5^Q!s<'!s}88!$9r$!#8/1=Y!z7-1DQ=9Q5T!vH&ZQ!z2+5T!yW0!sI+[!yZ%!s6+\!y],S=]Q7a!sA,^Q!yX/=\!xr&\!xr0S=_Q=I!s[,`Q!xh/!s[%t!s[$!x&-S=aQ=P!s[,b!v|,=[!wK-S=cQ=T!sN,d!sN-\Q5T!sN,e!s_$!s=$!v2%!vd+@!vd2S=f!xg%!}k,}!}k&gO1S=h!}k/p+07A!xL&i!sj/j!v|'}!x5$j!wb&k!}X&!s6'l!}[2!s>%!}['!sI$m!}[5p+07B!tD&n!tD/o!sZ&p!wQ&p!s6$!vt'Q=IQ!sI&!t0$}!}@&q!wV'}!t00C!t0&r!t0/s!t0&!#:>%=t!w~0Q=PQ!sI&Q=g!|}2p+07D!w34!u]%!xB-Q=TQ!s<'!sj+!tf/E!tf&!#:i-=!#:i$Q=w!|L0!s<&!sg2F!sg&x!|I2!y0%p+07G!tu%33Q7hO1S=y!tU%p+07H!xG&7LQ5^!s7%!st%z!xI$!s8/{!xK0!s@,!xM&!sK%|!xM/p+07I!s?&!wl&=}!s6$!x2-!sK,Q1w!$vv%2S=~!x4&7L!so&!#}|$S>0!wq%>0!wq3!sK,Q7!{<'!uJ%!%+S$!w[1!s>-!sT+!t7%L!t7&1!s3$!wG-!sC,!sS,!${\%>!#4J&1!v7$!$wx,S>3!x:&!t4+!sI$!$wF,S>4!|m0>4!{N&Q1{!s3'S>5!|j1!s>&Q!|_3!t'$!$w{,S>6!sg&7!w$%>7!|T4!sI&Q!|I3!sr$!$rB,S>8!sr&9!wK&9!|>4!sI&!|>1!so$!$ra,S>:!|67!s<'!|60!sb$!$rB,S>!#?y$Q>;!|'/!s<'!s\/!$wT,S><!u1&=!wp&!%3?&>>Q!{w'Q5r!{u/!sI,?O2Q7S!#91,>@Q7a!sF,AQ!{_/7SO2S>B!z|$S!{U0S>CQ=I!s^,DQ!{N/7S!vt%7S!#940>EQ=P!s[,F!zo,>?!#94->GQ=T!sN,H!sN,7SQ5r!sN,I!s_$!s=$!v&&j!sZ&J!v&-j!v&1!sI'KO2Q7M!v&/L!v&$!sF'M!v&1MO2S>N!uX$M!v&2O!v&$!s^'P!v&1M!v&&M!v&2Q!v&$!s['R!v&-K!v&0S!v&$!sN'T!v&-MQ5j!sN,U!s_$!s=$!#6-$,1!'G6%>V!#?E'!s;%!#?F+!sK-WO2Q6!$|-,S>XQ7a!sG-Y!#?=/6!zJ$ZQ1wQ61!#?@0>[Q=I!s_-\!#?A/6!$/a%!'Ht$!s\-]Q=P!s\-^!#>r+>W!v00_Q=T!sO-`!sO,61p,1S!sP,a!sa$D!t:$Df5Q6<g03jDS>bg03jjS>c!#HC&O2Q=CeS>dO1S>eQ!%I>-!sD$S>ff=Q6<Q>bQ!s\%!xq%Q=|eS>gO1S>h!uZ$vQ1wf!#D0$O2S>ifEQ!sE%j!vZ+f@O2Q1wf@!sL+kfM!t&0!#64%=meS>lO1S>!#5r+fHO2S>nQ1wfH!sN&S>ofU!t4&p!sO,PO2S>qQ1wfP!t7+rf]Q!sx%!1,H+fXO2S>tQ1wfX!sx+ufeQ>d!%$h,f`O2S>!uT$`!v2&fm!sI$S>w!sL,hO2S>xQ1wfh!vX+y!$W:4Q!#]_'!s%/!#i:1!#i1$8^O2S>z!s:06RO2S>{!$Vr0!x{$|!s:'U!s+$!'C|$!s@$}!sN'iO2S>~O3S?0!sS'S!s\65kO2S?1Q<:O3!s?&>}!#j_$?2!$[C/!$+|$!u28]O2S?3!s:'N!s+$PQ>|O!s:'!tR,!tk%hO2S?4!s:'R!tf0?1Q!$-R$!t[+XO3S?5!t[6!$XZA:_!$X;/?6!$-n;!s<15!$XK%6O2S?7O4S?8f7!sJ27!sJ&7O2S?9O4!s$%!#tiY!$-]E!#m\%!t=$:!#lO&?;Q:o!%,,y!tD/!y:$<!tD+=!saA?<!%X[,jO2S?!$-3+!tyD!$EP9!%>TU?>Q!%>A0S??!$S=M!#qn+!&q0$S?@!uJ&6_O2S?AO3S?B!$$[+!$$R$?>Q71O3S?CQ?<!$];'O8!unC!$>TP:q!u7G:d!$\u$?D!$>b0?E!$>b<!s}@88!$6#0?FQ:r!xDH!wn@:Q6KQ!#u[+?G!sua@Q7gQ!|2-H!|,xLQ6~Q8!t4,I!$B=:<O6S?J!}[~!#x?,?K!sVA!#yq$!$:X+?LO7S?M!ti+!zD;!|;F!%WJ&9RO2O3S?N!$:n2:d!|1&!s5%<?!$25$?O!$1k%S?P!$1n$?Q!tm&!tFG?P!}K'gO2S?RO3S?S!tI-1Q:iO3S?T!#40'O8S?U!$]b+!#tQUGi2N4__x!$\~$Ni2O4__x!$\~$Oi2P4__x7!s4$P!#u%%B!$EG+!s+$J!#>cD!#?Q'3O2S?V!#9^$W!s=,!s6$XQ1wf7!#C`'=Q!%K}&S?Y!#NQ&Uf8!#_x%!#G6%f3O2f9!#QT,!$Fo$;Q!$]t%Q1tQ87f4O2f!3?O%wf7!%JB%KQ1Df:f8!%Q>+!#No$f:O2f!%5n-f9O2S?ZQ1wf9Q!3B\$S?[!#k8'f8!#jQ,f9Q1TQ29!$6O%S?\!#jB$?]O!#jB&?\!xO&^!sc%!#jA&!u8%!s+P!$^3<N!s+$O!s+$P!#y:$!s+$!$^E/f0Q63Q1tQ3O!$I}$?_Q3LQ1wfOQ1}O2fkf]!'j?+fOp+083p,1Sflf6f2fqp!1w}&Sp!1U^%39p+07jOC!#zM-i2Q2H!$Q:$Qi2R2H!%9x$Ri2S3H1!s?%Si2T3H1!s@%Ti2U3H2!s@%Ui2V3H2!s@%Vi2W3H3!s@%Wi2X3H3!s@%Xi2Y2r!$Ac$Yi2Z2q!s2%Zi2[3H38!s3$[i2\3H3!$K9$\i2]3H3!sM%]!sk'^3H3!'bu$^i2_2r!t+%_i2`2q!s2%`i2a3H3!$U2$ai2b3H3!$3o$bi2c3H3!$]Z$c!tr'd3H29!s3$di2e2r!t+%ei2f2q!s2%fi2g3H2!tr%gi2h3H2!tr%hi2i3H2!tr%i!s+$Vi2j3H2!s`%ji2k2r!tY%ki2l2q!s2%li2m3H2!s3%mi2n3H2!tr%ni2o3H2!tr%o!s+$Ui2p3H1!tr%pi2q2r!sR%qi2r2q!s2%ri2s3H1!tr%si2t3H1!tr%ti2u3H1!tr%u!s+$Ti2v3H1!tr%vi2w2r!t?%wi2x2q!s2%xi2y3H1!tr%yi2z3H1!t:%zi2{3H1!sM%{!s+$Si2|2H!tq%|i2}2r!xr%}i2~2q!s2%~i302H!tp$30i312H!to$31i322H!tn$!wo&Ri332H!tm$!x6&4i341q!s7$4i352H!s=$35i362H!s[$36i372H!tc$!yX&!#6f$Mi383_H3pB0138i393AS5!s3$9f1f0O2n20!%SA$1012!s/$00pB0!s`$:3_H2!sS$:!sSE;3_H1!sS$;!sS+1!sS;<3_H!s3$3<!sSE=3AS!t$%=!sSE>2_H!sR$>!sR'1!sR6!v8%?2IP!vP$?i3@2IS!s2$!#~O,!$-B%QO2S?`!#6G'!s<&AO2S?!$%`%?!$%`+?!$%`%?c!s4$`!#6A'!$/'3U!$/'0VQ:2Q!$c;+!'P@$!#iD$Q1UQ8!$,g2!#GE%dfw!$`Gj~Q?!%n}&!$`G<!#ZL$_!$`G3?e!$avl!#?P%2O2S?f!t`Dw!t`$!%hp3S?g!t`g!#A5%AQ?fO3S?hQ6~Q!$^N'!vE@U!'UK%2S?iQ;Q!tn5j!#Wo-Q!#W]:!$Aq+!#UF&<:O3S?k!#V;%l!$At&?m!#V43TQ!$B;+?n!$B;,?oO3S?p!$:Io!#H#9?K!$\B$?q!$;2e!$cP,!#I=U?A!#F0/!#Pi$r!#G+G?rQ6KQ?h!#F],!$;}Y!#Ez$!xb2<DQ1sQ8Gf4O2S?!3>$%f2f3O3S?tQ1sQ;0!#Ea$u!#D%%6_!${~$!~d%vO2Q1wQ?vQ?i!#C6A!$<r7!#B^$!$d;$1wQ<H!$LD$?w!$Bf$<HQ<Jf7f<!$B%&9!{0-!$[>PQO!$[>:!$Zw?V!$Zw31Q!$ZA/ZQ:0Q<NQ<QQ<RQ!$=I=<UQ9XO2Q!$<:&<[Q<VO!$<#@<]!sZ&!#86%<cQ<^O!$:]@<f!sZ&!$9K%<lQ<gO!$98@<o!sZ&!#|f%<uQ<pO!$7k@<x!sZ&}!sZ&~Q<yO!$6F@=2!sZ%!$54&=8Q=3O!$4y,Q=9Q!$4Q%!#wG+=@Q!$$|/@!#h#'A!$$n1!s@%!#w&/=F!za%=F!s\&!sU&=IQ!$35%!#ve/=!#oN%=M!$#`4L!#vH4!$1<&!$#F1R!sP2=WQ=V!#ut-!$0m%!sB$Y!s+$ZQ=]Q=^Q=_Q=`Q=aQ=bQ=cQ=dQ!$,33p!$,,'S?xQ!#~|-AQ!#~|1A!#lN'i!#oy,?y!#~o%!$,2%?z!#s&/=n!vQ&n!#s#0?{!#~]%!$+K%?|!#s%/=r!vY&r!#ox0?}!#~K%!$'x%?~!#~N2!$'=%!#p',@!#~Q&!sA%S@1!sZ,=vp+07E!sR,2!sm&!$'@%@3!sL$xQ!#~@-G!#yq,@4!yw2!sI%H!sI/5!z10@5!z1'1{!s3'S@6!z<1!s>&!#~@8I!t'/!#~0$S@8!w-%@8!zY4!sI&!#~@8J!sr/9!sr&:!wC%@:!zv4!sI&!#~@5!&,o,S@;!{07!s<'!#~@4!&0B-@!#}b$Q@<!{J/!s<'!s\/M!s\/=!u1&>Q1DQ>>Q>@Q>AQ>CQ>DQ>EQ>FQ>GQ>HQ!#{f1>JQ>LQ>MQ>OQ>PQ>QQ>RQ>SQ>TQ!#y41>VQ>XQ>YQ>[Q>\Q>]Q>^Q>_Q>`Q!#vR0Q>eQ>fQ>hQ>iQ>jQ>kQ>mQ>oQ>pQ!#ss$!#sJ%!#sf'!#s@$e!#t4$@?!sB$!#s\&!#t&$@@!#BE8!#BK7!#rO'>~!#r'9W!#B]$@A!#B]$@B!#ql=!sk+!#q9::WQ;UO3S@C!#q3$@DO3S@E!#q0F!#ps=!#p?$5O2S@Ff5!#qO+!#pG]?;Q:j!%Ej\!#B8?DQ6~!$fm+!#J>A!#oS$!%vCI!%`O35AO1S@GO!%_kCO1S@HO2S@I!#kP/O7S@J!u{C!#jva!$aS$!#jv'!#HDZIQ:l!sdE!#hbq!$oG$@KQ6~Q!#h,I!#gl$!#HT'!%F=-!#gWT!s+$N!#H7>!s%&sQ?Vf5O2!#AI%;PQ2<!#7_%Hf2!#9X$wf5!#ed-3f6!#ed38O2f:O2!sv$!#gJ&!#eZ$@L!#eZ+6!#BK$!#eZ$7!$Q'$f8Q1XO2!#ea&@M!#VG$@NO!#VG&@MQ6g!s]$f6Q6_O!#e^N!#eRB!#If+63Q1wfN!#8P%O!#e$,Np+07kp,1Sfcf5p!2[h&Kp!2H6%31p+07bO=!#J%-!s+$!ww%R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$_!s+$`!s+$a!s+$b!s+$c!sJ-d!s+$e!s+$!+KZ$g!s+$!+K/$i!sz-j!s+$k!s+$l!s+$m!s+$n!s+$!#b,%!s+$!&Qd$q!s+$r!s+$s!s+$!+Kp$!#a]%!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#a5%!s+$|!s+$}!s+$~pB21!#g/$!#eG$!#`i&p!#`c,!s2$!s+%5!s+$!#a;$!#`L/pB0138p!#`>Gp!#`7Gp!#`0Gp!#`%Gp!#_zGp!#_tG!ur$?p!#_h1<L!|J%!#_G&!#_<$<L!{w+!#P73Z!#P70]Q9~g03kKS@P!#_A16d!#AF'6W!#AF+!{q&QQ?df1fU!#>{5!%&x93!%&x/@R!$t;`1!#}C0@S!#8WY72Q8AO7S@T!#{_v!$$8$!&2@/OO2Q8=!%a-+;IO7S@U!#ZWB!$}UH!#aE'O7S@V!#8sQ!#8a7wf0!$u&$@WQ1sQ;!%dy$@!2AP$!%U=&!1un%@YO2S@Z!#B9$[!#9<$Q1wf3Q6!#7D<!%>~7!#Y`$!#YU+f7f<!%>p5g03l\S@\Q@Q!&=+3g03n@S@]Q@QO3S@^!#L2%^!#9x%!$tI5!#`~,!$|@8!#D}9!s6+:bO4S@_O4S@`!$79+2!%?%/@a!$6^~!$6^'yO2S@!%+Q'@c!saA@bQ6KQ!&=:'!$/oa@bQ7gQ!&hC'!#c;CY!{bF@SO7S@dO8S@eO!$}?c!%>%+7}O2S@f!#@T,1O3Q!z{1!{e%g!z~H!%=o&@h!{%$f4!&7O:Z!#6P3iO3f7!&7N$N!{M1!#8P$!%+t>?l!#L~1S@j!{3+!%F,E!#H?D!$6++@k!x@O!#g[A!$9m'?AQ:d!$9_,!xQc!x<$0f!'BA%@Zf4O2S@l!$,d+!#s#%@m!#nH$f3O!&Jj-!xJ>!%&^,!#fv$!#fr%!%C2/f0O=!#ftMJ!#t^%!%C4G9\!%3IA]!#=z0`Q9}!#==F!#4DZ8AQ86O7S@n!y/k!%&j/^!&D}+!#:lUS@o!#:o0sf2Q8DO2S@p!~g$E!y0%q!%I\$9^!~E4!#:?7S@r!#:B%V!xy$f3f6!xu6Q!%/i+\!%fd'9_!#Bx7`!w|1bQ9|!%8GD:RQ@BO3S@s!#tt$@t!sH,@E!%RXG!#:T$u!%[6Z!#R^D!#A5%1!%uw$@v!s-$!#V6/!#XPF@v!#:<L!#C0[!t3+Q;I!#Ut~!#Ut,!v<,;O3S@w!{]&5}!#V&$x!$?f;?O!%SV$@yO3S@z!&#:$!vnG!sn%@zQ?R!wN%!s7&!tI+k!tI%{!#Vr1!%SkS@|!zy0!#K|'1af0!#D`%}!s-$!%e6'Uf1!%\e$@~Q@!#i@%!#E>,1!&OH%f4O!$=9,4O2SA0Q;2O2SA1!t503!&SD$A2!vn$!#Va%4!#Va%5!%$c$A!%T}%A!sn$5!%vP'!sj$A5!$-,$A6!s4$2!v;%2!#>JOA7!#9%$!%U6'!%UD%1\!%U@,!#>//!$0128uO2SA8!u;%!#OR0A8!ta+!#3X3b!#3X0fQ9{!%s>/!,HE%Q7Sp+024!&8M,rQ!&82%A9!%n,Lp!%n,D9e!#:YAf!u%1hQ9z!$\}4!#]K5!#5m2!#ge&:RO3SA:!$+Q2:T!$Zq';U!#hx$A;!#g}'SA<!sw&A<!$Z;C!#I{04!#6M$A=!$ZP/A>!#Jb':`!&3K/A?O4SA@!#<hY:gQ!&_5G!~l?!&3zC5YO2SAAQ7NO!&3zP!$UcRj!#4eFAA!$Uc$ABQ!$Uc/AC!$Uc<!&18B!sr&!%m+'AD!&3#t!&1GB!#8[-:e!#;q$AE!s-&F!ub2G!ub>!$YIA!sr&!ub,H!#<@~~QA!'0Y'AIQ:r!t9/!zT@uQ!&1&\!#9{,G!#D:-!s+$!$Qp&B012K!s+$LSAJ!#3eA1sf4Q!&bO$K!&Df$!&0T-4Q5n!#9&$!#O9&O3!$QD%7!#:u%5!#:u$AK!%q?$ALO2!&05'AK!&/f'!s\&:!#8L&~!#;m$AM!&0B,;!sZ$M!sZ,!#;h-6!sW&NO2f=!#8v$;3!&/k~2LSAO!%rD%6Q;7!%rJ$Q?V!#;0'Q7Sf3f6f>!&/;1!&/6;g!#GP+e!#:v7h!#8s0iQ9y!#:v/!,cj%Q5op+028!&/6&o!x8$!$#A$o!&/6,AP!%_lH!}u@OQ7gQ!'4='!zdA!tV,!&/6$nO2SAQQAQO3!wO%!&/67ARQ1{Q5o!&/6$ASQ;=!s4%!%az^!&/1E!'6WH!&/1MAT!s^$!&/1$!'6E&7!&/14AUQ!&-|^k!#?uEd!#?uAi!z$1nQ9xg03odSAV!#D{$!%Fe%f1!#Dr%WO2!x>&XQ;nQ1UQ;m!#Dp%!&/N$45!s,'+01R!#OG;!%{15T!%z~+AZ!#OL,B!$sKH@!$sK/!#kR/A[!#?fY!%yXH!&xJ+A\O7SA]!#9dYAI!#jK$A^!zrC!#V[E!#<^$;^Q7NO3SA_!tq+`!#<-A_!%yufAa!#bo2!%iL&7}O2SAbO2SAcQ@l!#8'$!%yu$;e!yq&dO2SAeQ1wQAd!%ydNAf!#]R+f!$`[$!#W[6SA!2jY$t!zh$A!'6]%AX!{U'45O2SAh!zH%ie!{/1!{2H!$};$!{2$!#c9,A!#c9N!&%y[;Z!&1+$Ak!#\zN!#T0-!%wO-:tO3O3SAl!$lb$Am!y^+nO!$L+[SA!#]J1!&$/+f!wB$p!&#y2Q1Uf3!#R,%q!#49%rO2SA!%Wo%AtO2SAu!y<G!#>'$SAvf0Q1wp!%uL$zO2!&$5>!#Qs0!yO&;nO2e!y-9!xX~!xX-:gQ;[O7SAw!xXJ!#K#$lQ?RO3SA!#Yp$>!#EX,!x<[y!x<8f5Q;!~F$z!#Vj&!%\Q%A{!~3$!wsO|f0Q;5!wiOQAYQAhO2eO<!$_w3lO2SA}!$_w$!#Vl1}!$_V<n!#;r0oQ9wQ!&Ck4AX!&CP$;FQ;GQ;SQAg!$R>OlO!$R>Wo!$R>29v!$R>0qQ9u!#Vh4!wy,!#=0>!s/%TQ<:!#VA'!#5/-!#<}1:a!#eK%!{_CAk!#;o\!$?4F!#S4<?L!sd-!#RF9!#R/H!#60'@yO3SA~!#bR'!#<`'!#b<Y!#O?;SB!#O,>Q;!&g'$B1Q1sQ<Ff6!#NG&;!#N=$!#N:'1Uf3QA4O2!$8u&!#6b%Tf4!%~r'nO2SB!#aEP!#Mi;SB3!&VJ%!#E-';dO2Q6jO2SB4!#EE/Q;}!#83$B5!&#]&2!~^%!#zP$7}O2SB6!~k,!#>+/!~o%;!~o0!~a3!tC$7!tK$!~a2B7!#RL%!|t6q!|t1!&u>'Q!&7=5!'4q%f1O2SB8O2SB9QAXQ!&6dA!&6OQO!#=@&q!#yT$3SB:!&66;:d!&66'NO3SB;!#O3G!zX%!yw'!#O<%QAQQ!uK%<!yP&0!#JD$!&6&&!yP$=!#OV&!y<%f0!wm%O!&5|1SB!%IE$!v\$B9!&6#$AXO1O3SB?!&6&0!vt'!wf$SB@O1SBA!&6+2!&5g9@p!&5g$f4O3SBB!&5\4Q!&5W,B@Q3=Q:FQ:Ff4!&5W&F!uz,!sz/ZO1f!wB$C!&5I4FO!&5I$FQ!&5-'F!&5-'!#zK^!&4@-!sH9!'@E,<5!#yRPSB!$#U,<8!&D-2}!#HaCDSBE!$#/,BBf5!$+#$!'<O0!&3|7f2!~[&F!y`&O1SBGf0!#I<%!&3|Nj!sh+!&3|As!#S/AtO4eg041BSBH!~]%O2O6!s$Og041cSBI!s}/!'&/%~Q:;O3O4SBJeQBJg0430SBK!sB$!tU'ZQ:G!'=4$8PQ9t!s/'!'&s&!''F+!''X'!'+,&!'+y+!',D&!',r+!'-c&!'/6+!'/i'Z!t$4!'1>'!'1k&!'2{&Q!'5F+E!s\4!'7v'!'99&!'9\+~!#6>&O!%Ii,SBL!s5/!s$9SBMf0O4Q!vm+ZQ:GQBMO4SBNeQBNg044DSBO!#3_&Lp+06]Q2rO2SBPQ1SQB5O!$/c%!sI2sO2SBQQ1SQ<I!#42$R!sL5!5UM,O3SBSO2SBTQ1iO3SBU!sU<j!sU&VO2SBWQ1rO3SBXQ66O2SBYO2SBZ!'\X$SQBOQBRQBZf;!s1$UQBYp+06Q!s4$XQ66p!'['$Q!%KY'!tC+!uV%!',R']!',RSX!sH&<I!s/&;~!s/%f!'DM%QBCQ!'+jGB[Q9@!5Y{&!tn+Q!tn&B[Q9I!sD4T!sD,8u!sD4W!sD-zQ1qO1SB!5[,&66!#=N$O2SB]eQB]eg044_SB^QB[!xL&qQ6VQ1Dg045mSB_O2SB`Q!,o{$B_Q1PQ9@O4Q2qQ!s=0_Q9I!s=6!tp$!s=5jQB\O4Q2tQB`!v@,SBaO3SBbeQBbQBOQ1s!%9G$!#5L$!'TFR!s%~Q12Q2;!$]yD!s$_SBcO1SBdO2SBeO2SBf!xR$!$k6'hO2SBgQ1wQ1hQ!sM%!s9$i!sM&3q!vX$!3Bd+2DO1SBjO2SBkO2SBl!sv/p+06!|m$m!#UI%Y!&Wj$BnO2SBo!tI1{!#3V$7LO2SBpO2SBqQ1wQB!5`N&Bc!u7%rO2SBsO2SBt!sg0;{O2SBuQ1wQ;{!${N$BvO2SB!%\F$sQA0Q1wf4!#FD%xO2SBy!sh0BBO2SBz!tD$B!sh&!s{$|!#31%!s_$~O2SC0O2SC1O2SC2O2SC3O2QBOQ3LQB!%/v&;CQ!&kA1lO!&kA/!#?q/!#k$T!#\u:BQ7B!#udJ!'Xm-!x[$C!&M&'!#@CFDSC5!#@=&sf1Q7!&+V$f1!ss$!#@03DSC6f0!&z7&!v/5O4QBOQBiQC3!s/$gQBh!vCy!#yV@=Q6~!$JE,;BO7SC!vpJ!$L[$@w!veR8!ve+Q1tQ40f!$4'%SC9!|,'af1!$3;$C:!vz9;f0Q3J!#NZ&50!z+~!z+/!#ckF!+%T+SC<!vgI@wQ6KQ!zNT=!zN/1tf0!3lw&C>Q1wQC:!zY<?!#S+$40!v`$O2SC@!vj;!zg&lQC!~T%qQBk!~T3!-5j++04Q!wR~!wRR!~K%3r!'~V-!#32Tj!$Fz,!w_IA!w_5rO2!#36'j!w[9Bf0Q3q!vi>!wQ&oQC1!s/$mQBn!wQ2!#9p$[Q1z!#Cj$[p+06R!#72~!#72-!'8Z-74!vLKC!#6U/9!vE'!u9$!vE6D!'2L-[!u]=!vL&tQC0!s/$qQBsQ!#V`%w!5oN&CE!#='-f!#46%FO2SCG!|R$F!s8%H!sJ,3f!|q$IO2Q7!,PU&3SCJf1!$iG'00120!$h,'!s+%12B!s+$3SC!#X-$DQCEQCG!uY-B!s+$3SCL!&fm$[!+$}K!#7ND!$#D,!w\;Q=|!%CD1CM!vq&M!u$,1sQCGQCH!v<$If2O2QCJf0!urKN!ur-H!ur7O!ur'Br!urm!~$&r!-:zD!%H8$Br!%FH3CP!v&'!yo&wQB~!s/$uQBv!}=4!&i3/]!&i3'[!#sf$CQO3SCR!$ww$CRp+06P!}[~!}[/<2!}[-<!'0YJCS!}[/<7!}['2<!}[9T!}['QCR!uY;!vf&yQB}QBOQA0QBx!#uA5!#]LT!$m]D!#ue,72!$WxWCU!#j90sQ2=!~w%VQ@qQ8G!#]P@!s+$HSCW!%Ee&f6!#Hy$CX!$#@$6f9p+04P!$Wq2!v=g!$[iN86!v=YY!ts0@pQ@qQ@f!v3IZ!v3&tQ1uf6O2SC[!v3?!y^&|Q66!s/$zQB{!}F&CUQ!w%,!#d}/]O1f6O3SC\!{&%,2spQC\f7!w<{!}H:8A!}H1!wXE<!zoZ]!zo2f2!}~%@q!#eG$!~%0!wf@^!wf-QC\!v\BO4!#\/,!#\7/!#<g%g047;SC_!#\9%^!#\9SY!#[w&p!#\9&{!#\9%4!s@'B!#\9HC`Q8sO2SCa!$0~$CaQB!$W0%!#SA,C_QC`Q8tO2SC!-VM%Cb!sO=93O2SCc!sO&c!#E#$!sO84O2SCd!sO&d!$u{'!sO5BO2SCe!sO&e!#:w$!sO8CO2SC!'/<%Cf!+##&!sO6[O2SCg!sO&gQ7}!sO;rO2SCh!sO&h!sx'!#^T+!s$'SCieQCieg048ESCjQC`!#^W%2hQ1DO2SCkQ6Y!+9@%8sQBdO4SClQ2qQ!s@0t!s@&m!s@393QBjO4SCn!s@44Q1zO4SCo!s@4BQBrO4SCp!s@4CQ2<O4SCq!s@4[Q7}O4SCr!s@4r!sZ&sQ2tQCkO1SCt!yx3SCuO2SCveQC!#>e%eQ66eSCwg049TSCx!{_&_!{_TZ!sH&<!+&X6\O1Q<X!+&K'5!sI1@!sI&f5!+&K<!|&0QC!{V$yeQCyQBOg04:cSCz!#j9%^!u:&`!u:T[!sH'{!t`$!#^Q$C!}w&QCR!u5&6!s7'\!~$J|Q6Yg04<1SC}Q2oQ9aQ2vO4SC~O4SD0Q1sQ!u4-!sU$Q!sP&PQ!'~w$9RO3SD1!s^%D2O4SD3!s^?T!sP&4O4SD5!sP?S!sP&6O4SD7!sP?Y!sP&8O4SD9!sP?m!sP&:O4SD;!sP?p!sP&<O4SD=!uHA6OO4SD>O4SD?!szA!sP%@O4SDA!#ay$DBO2SDCO2SDDO2SDEO2SDFO2SDGO2SDH!#a~$!#3d$5lO2SDIQ1tQ5~!xs%DJ!#G'a!#]^Q{!#U<PDK!tg&!#]M+UQC:!$g0%!#G;5DL!#]K02!#Iho!#\ZK!$<A$f!ucRM!uc'>!uc$!u`%}O!&le$!uc7Nf0Q!#\D,2!#Ir3!#9O'!#|8$C|!$k$$DO!v`&!t6&DO!t6,O2eg04==SDPQC|Q9aO2eQ2op-0g04>HSDQ!zM&C~O3SDRg04>eSDS!zq-g04?oSDT!sO0UO4Q!sy%DUO2!+M=,101eQD0eQBOQD3QDH!zo,!&q`+!'X}-[!'X}-SD!&{M%D!&zX&!uJ'!&{]%7LO2g04@LQ3`O1SDX!t&&3aO2SDYg04A1SDZ!&QA'D[!|<'j!sr&!&^y%D\Q>N!#CC-SD]QDZ!&T~'D^!s_'rO2QD\Q>B!sT1_g04AbSD`Q1[!+'3$Da!#Rj%1[O2SDb!sg'_!#>9$1u!uQ&c!so1d!v='!s\$eQ66g04BJSDf!t$%f1O3!#Un$i3A2HapB013ASDgQ!sS$!t4'!t%$h!yn,3ASDiQDZ!w1%jO2SDjQ!4Xq%!&P\$Q>!3D@/SDkQ!uD%3HO2SDlQ!u9+3H!u9+3I!#Fr0SDm!tV&!t~%3H!t~,!tx'n!tx0!sh0!sF$o!tF&!ux%pQDbQDe!vj'\!t>3q!t>01[!t>5r!t>0!sh0!sF$s!t>&5kO2SDt!u^,5k!u^+64!tF3u!tF05k!tF5v!tF0!sh0!sF$w!v~'vO2SDx!v~-v!v~,w!tF3y!v~1v!tF5z!v~1w!tF3{g04BnSD|!}34i!}31}!y]$!sn&D}O2QDh!v9'!}p5k!sc1~!sc$!u41QDZp!&~~+E!#be,k!|d%!wi&{p+06m!sL&1O2SE!u{1E3QDZ!%99%l!%c',E!&f,%E!'rP$uQE4!u6+!s?%!xt+!%9x&n!%9x1!w52E7!zK'|O2SE8QDbQ7_Q=m!sL19!zC1|!w[4E:!sH&E6!wS0E;!t-&4mO2SE<!xs,4mO2Q=|!t61=!t604m!t65>!sH'\!t61?!vP$!&nt&1!vz&@!&o],EA!vB&B!v['AO2Q!vP+=A!v93C!$Xw8!&#z4<:Q:YO3SED!%c83!#=6'!$`LE!s=:!#@#D!%,O/eQ;]O3Q;_O3SE!'qp'!#V<A!t3G!'Ij-!2ku&O3SEF!t2372O8SEGO8SE!&L<x!'^@$e!tF&SEI!%1~G!$\9J!&1{%!&HR&SEJO!&$rm!}U&!$[Z%AW!#3V%!#4&$!#aK&SEK!#3W%!%`2$4O2SEL!s3&6!~Q,Uf3!#>v%!zx1!3~i+!#Z?0!&$v21wp+07!'^I$!$&y+72!#5U572!#5U-Q5`O2f8p!-mp%6iO!&>t$=i3B9__sat250!%Zn$Bi3C!s9+!%Z{$Ci3D!s9+!&=W$Di3E!s9+!&=v$Ei3F!s9+9!s9$Fi3G!s9'!&E+$3Gi3H!s9+!%\T$Hi3I!s9+!&=o$Ii3J!s9+!&>6$Ji3K!s9+!%\o$Ki3L!s9+!u4%Li3M!s9+!u4%Mi3N!s9+!u4%Ni3O!s9+!u4%Oi3P!s9+!u4%Pi3Q!s9'!&Fx$3Qi3R!s9+!u4%Ri3S!s9+!u4%Si3T!s9+!u4%Ti3U!s9+!u4%Ui3V!s9+!u4%Vi3W4cstr!s4$WQ=9Q!#EH%!''7+5`Q1uO3SENO1SEO!$M3+!#;C/\!#;C/EP!sG$TQ5`Q5^QEP!#Bn$EQO2Q1{!s6'!%z/0!s;&QDc!#IO,{!t74]!t71R!t$&S!#>p$ES!#<d/Q=IQ!sI&Q1w!uA&2SE!4sW$!s7%!t15^!t11U!t1&V!|f%EV!%zR3!sI&QE!+^E%!#>\6_!s{1W!tc&!%z^/!s<'!sn+!tk6`!sn1X!sX&!'4W/!s<&SEY!sk:a!sk1Z!sU&!&'>$!&#k%6c!#??-\!#;b%]!&#n16d!sL/!um%!&#n&E^!#?8%!xb$!s3%SE_!&'a,E`!xh$!sA'a!&#t76e!t1/b!sR&!#d<%Ec!#@D/SEd!xb$!sL'e!&#z76f!sx/!'3h$SEg!xN&g!&+?0Eh!xQ$!sL'i!&$$46g!su/!'3<&!&+M+Ek!xK$!'3m%El!&$-46h!sh/m!sO&nQEm!sk,o!vq$!sB'p!se0i!se/q!sI&rQ!'6[06!#Oj%Es!#A'-t!sT&u!xG,<w!x50!'Ep%O2Q<x!x&/vQ7a!sC'SEwQ!'5s96l!tE&!'2@,SEy!s]&z!x5&z!x52{!x5$!sL'|!x54UQE1!sv/}!sP&~!x3&~!x31F!}^%!sL&F1!'5g76!&2`$SF!'5j-F3!x>4F4Q=TQ!s?&SF5!&5P,2Q=1!sN,6Q5^Q!'GN&F7!}C-{p+070!t=&8!'>t2F9Q!&5Q'!#F$%F:!&5Q/!&^>&!&5Q'!#X,&Q=:!wj-F;!&5Q%!'GC%F<!&5Q0?O2SF=Q1wQ=?!sg&!s`'>!&5T%!'F~%F?!&5T0D!w-%=D!w-2@!&5T%!'F/%FA!&5T2!'D{$!vm0B!&5T%!'E>%FC!&5T,Qp+076!sR,!sm'!'DS%FE!sL$!&vZ$!&0b~!&0bTfM!&}t$FFQ1sQ!&~;&!w'%SFGfU!&0\$FH!sE$!&~1%!{k%SFIQ>sQ>ufe!'#H/!#:y$QDceSFJO1SFKQ!&1@,!sD%SFL!#yd-!#E20!%GH4T!%G:2;UO3SFM!#L$,!sF%YQ?2O3SFN!#jJ%!%bG1FO!#zh+!v-$!%Fk,!%G<+!%GL3`O4O4SFPO!&0A[=!$~F$FQ!#JhC!s=9!&w2VEF!&w22FR!#JZHEE!&va2EF!&va$FSQ?<O3SF!&lJ'8!#M2Y!+RwI!,M`'FU!$sk^;[!$@aJ!&pS%!#g^&SFVO8O8SFW!$s>i!{V8ELQEN!&m_+FX!#F>-f4!$qS$9<O!#6O&5`f2O2f5O2SFY!#B2'!%CI&:x!,N^$FZO2Q1sf9Q!+K<+f4!#ei+SF!3wv2!s+/!#N26!$sW5SF\!$?O,7UO2!&ka%c!#C5$F]fc!#NP&Ufdf2fip+05fp+07L!$rw0!s+$!v|%!&,G~!&,G~!&,G~!&,GS!#n;79=O2SF^!#ko0F^!y+,O2e!#m;&1!#n6'Q!#n1'D2O3SF_Q!#n+/Q!#n#'!sE%`!#n#'F`!#n#53!#n#$5QDG!#n#/!$yj+CQ!#Ir%SF!&e,%FbO2SFc!u#'!&e0%F!,F8$SF!%1s6!#9<1<:Q:[!#8b5f!#8b'!$x?-!$8b9!&&XZ;Z!%>N$Fg!#Z]N!%7I+Fh!$4|WFi!v00CVQ?!y$'AtO2SFj!~T@!$4y&Fk!$MJ']!$`<$FlQ3P!s6$!~;&4np+06T!%=41Fm!#=}1!#5V5!wm,\!%]h$Fn!s:&F!&c,,O3SFo!wp,!%70C!%X@P;IQ!+HT>:gQ!+Gd$SFp!xoC!%\7S!+dd>:lQ!+ct$SFq!z8Z8?Q:oO7SFr!#<,Zq!%:9$Fs!zyIA!#|h0SFtO!&dN`B!%XX9Fu!ym?!%WD$3Q!+I~&4Q!+Is$SFv!sB&!#jR$UQ@Y!%W/$Fw!%W`,7Q1tQFw!+`|+FxQ!%1<$9O2SFy!%X+$;!s@$zQ1tQA!#Ic$!#<@Q!%WVBF{!$Tu-!|+$|!%Wf1!%0H'!}A+Jp+04Np+04R!}K%=!}K/!#8e8AO2SF}!#6j%~!#8h+}!%3Y$!#J0%G0!#8k&9T!#8k64O3SG1!#8k;!sE$2!#8k'G2!#8k55!#8k$7QDF!$#l6{Q1UQC{!#QC2G3!&%Y$G4!#?]$G5!#;$0G5!#;$+QDXQDYQD[QD]QD^QD_QDaQDdQDgQDiQDjQDkQDlQDmQDnQDoQDtQDuQDvQDwQDxQDyQDzQD{!#u~%h!#P:%!wk'h!#u{-Es!#vZ3Q!#XJ%!sH'q!#qv-!#X{'k!#uH?QE<QE=QE>QE?QE8QE9QE:QE;Q!#x}%{!#UO'G!&JO$SG7!#`Z%!t5$G7!#xu4F9!'3z$5!#x_6!#Uw&!sX&=1!u'2!#tE&G8!{i2!#OCL;UQ?k!#Nt5!#Nq1!#Nw%=!%nY-!+7n5A?!&9rG!#sO[?B!#s72EG!#L{[?K!#P-$G9!sgD!#L&?@!+8Z0G:!t^ZE!%Bs1!#sC&!#Lpa!xz5!~<'f!}u%O2Q!#s:'Ap!#Ls$f5f3!&Ss+uf5O2SG;f8O2SG<!sg,4!#sI5!#6~E!#L@/f0Q3PQ1!,Y3+71!#c9,G!&dJ%G>!$\~$G!-YL$G>!|N&G8!|N,f2fTfUp+05AO:!#6{+3B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!&M3$N!s+$O!s+$!'-5$!wZ$3!#JB$!'-;$T!s+$WQ=9Q!#5l%Q!#p#/!#d',]!#Gl$G?!',-7G!&rJ&!#p6$G@!#6a%AO2Q1{!s6'!#p60!s;&!#p66!tF-^!tF&B!#7u3C!tI&D!t:&EO2Q1wQGE!#4M/Q=IQ!sI&Q!#p=1!+3s&GF!#4c$GF!#ow3!sI&!#ow3!to-`!to&G!to4H!to&I!#6U%!#p1/!s<'!#p12!t$-a!t$&J!t$4K!t$&L!sj%G!'p,-Q!s<&SGM!s}9b!s}&N!s}4O!s}&!#u<%GQQ!#k?$!+5K%Q!'zD36!#Mr%GR!#h7,G!'ez'}!t]$S!#:;%!xw$!s3%SGT!xz2!s>%!#kA;e!t6&!+$z-G!+$z%GW!xg&W!#;L/!xg$!&wV%!'z'96f!s}&X!s}/Y!s}&!&~/%GZ!y+4!sI&!#kB/!+6f%!xT2!s<'!'yi6!#>T%SG!,xZ,SG!#tN%G]QG\!xD0!s?'^!sm3i!sm&_!sm/!&o6$SGaQ!#kG&!#pD%!#kD-6k!wp&!#kD&!$77%O2Q<v!wg0!sB,!#k>/Ex!wA%Ex!s^&!wA+p!#p>'!#k5/E!&50%E1Q!'y,4!$87%!#k/1!#o3%Q!'y,2!s>'!#k%+0p+06o!vS-p!+7X+GbQ1DQF8!{8&!#7O%!&yB2!%{9,SGc!{,1c!{,/!s3%SGd!{,2c!{,9!t'$!,lw,SG!+?,%G!$\?%Gf!zz5e!zz9!sr$4!sr/g!sr&h!zo&h!zo5g!zo5!so%5!so/i!{%7!s<'!&yB46!sb/!#xc%GkQGj!zv0!s?'l!sb07!sb/!#xZ%GnQ!&yH~!&yHd!#o2$QFKQ!#nZ,Q!#F7F!#nF5X!#nF$GoO3O3SGp!#FSB!&Yt2!#FF+!#Fm,!#nF$O4SGq!#FVB!#n#[!#m9J!'dt$!#lu,SG!#V^C!'>5D!#F/,!#k>$!#EI]!#k%4!#ju'?vQ!#jU,@g!#E?'4O3Q!#j3Zf0QF]fcf\fN!#i]$ftfz!':{0!s+$!#iW~!#iW~!#iW~!#iWoQO2SGs!#UU1s!#iW69S!#Wj66O3!#Wg;6O3SGt!#Wg+t!#Wg57!#Wg$9QDE!#Wg+G4!tZ,3!&o-$!#;?$!#3o0!#i%5!#{?0:XO3SGuQ:Z!#z~6Gv!#3^<2!#z\\KQ8A!#v|D!'HA-!#SFE!&}|'!#iNP!~5,sQ;!,~-$GwQ<E!w-&@m!#Oi3!#iI1!%,M$!#:J&6^!#Y^1SGx!#OE%xQGCfAfB!%]}0!#8i5!+`5~!+`5_!'&[$!$cJ,!#e[W!ua0!+`&+!#Td$!{0+!#6,K!&b2-!w&%<fBp+04RO7SGy!w2/!~>9JO2SGz!#V-&!|b&z!tX,!~>-Y!~>78!~>>8O3SG{!~>,{!~>69!~>%;QDD!$cm>f6!%d$$G|O2SG}!%je$G!$X~$SH0!#4N%SH1!u9&H0!#}0,H!#c'C!$Zu0f;!$@z&!t5$H!+WL$!tj&H3!$Zr=f=!s`/!#Sd/!#;f%!#d>5pQDqQDrQDs!#dJ;E0QE3QE5QE7!#c#/!#c?/BQ!$V]L@AQ:X!#aUJ!#5T0!&tl22!&Qo$H4O4!&t^-!&8v-!$WM~!$WM/!'v^%!uw$3YO2SH5!&^%$H6!%r;&H7!#bIm!tpFH!&:b'H8!$VRG!#a|=g!#a|5!$VAt1Q!%mv+!#ay,!$UXK3PQ1wfMQ7}O2fM!|$$!|53M!|o19!|8$fAfPp+05C!$UO&pB!#`s~!#`s;U!s+$V!s+$!#a#$!#3n&:Q!$R'7f7!uE1;!#Rm%!#`p$H;!sd&<!#Rp$!s6&!$BQ,H=Q7a!sN,>!$R->f8!#5_$H?!t=+!#ax%H!89q%HA!#3~/SHBQ=IQ!sL+CQ!$R%=f9!u@1!#ag%HE!#5U$HE!$CA0HFQ=PQ!sL+G!$R+;f:!u+&H!t%+!#`y3SHJQ=TQ!s?&SHK!#a#/!#7'&H3!sV,L!v}$!+gj%H!#`R-!tF+<!uF1N!sR&OQ1DQE]QE`QEaQEdQEeQEhQEiQEkQElQEoQ!$ME$!$M$$EuQEvQEwQE{QE|QF0QF1QF4QF5QF6Q!$Ht$!$HO$F:QF;QF<QF>QF?QF@QFAQFBQFCQFDQ!$EQ~!$EQaQFFQFGQFHQ!$Dw&!#Tk1!#t&M!#Tq'@AQ!#Tc$!#H'4HP!#9aE4QH4O4!#tJ1!$D$F!#T`~HQ1DQH7!#T`1!#7|Y!$BWBH5!&Lv0HQ!$BW^!$C=/FVO8SHRO!&6Bj!y98!#V#-B2Q!$AV2BxO!$AK%FZO2Q!$A9gHSf0!$}<'fpO2SHT!#VK$pp,1S!#VM%sp+05f!$A%~!$A%~!$A%~!$A%~C|!&DR$HU!#VP0HU!#VP7m!#K86:O3SHV!#K;;!sE$W!#K;'HW!#K;5;!#K;$=QDC!#VS,~O2SHX!#Lr&}!&:a$!#J_$Y!$@_D@A!#c5+:ZO3SHZ!#5L5[!$@mM!$@K<!#V?F!sd:72!$A1$H\!#V^N!&X4+H]O!$A1VH^!vZ0GwQB!#Ni$uQAdO2SH_!~L@!$A1&H`!#E6'8!%Vy$Haf8!~5$;p+04n!$A$1Hb!$A$N!x,%!&xO'TO3SHcQA;O3SHd!$AD$He!sV&He!$AD/Hf!$}+N!$A,;A\O7SHg!xJC!$@dQg!$B,@j!$B,&Hh!tGrlQ!&sw?oQ!&sJ$SHi!{4ZAIQ:qO7SHj!{4I!&`J'!+-G%jO2SHk!'-J%!$AZ'HlO!$AZxHm!zG?1sf3QAbO2SHn!$AK%5Q1tQ@~!$A@,6!s8&!$A@'HoQ:}Q;!#XG&!$WH$3!&Iu%!#\;<!#O/C!#<<$!s+$!$A;0Hpf!&qk31v!%^&$!}A-!$A,,!$A$F!wP$q!#Hu%r!#8g+q!u>,O2SHs!#8j'p!#8j6<O3SHt!#8j;!sE$u!#8j+u!#8j5=!#8j$?QDBQ!&3R$FcQFeO!&v+&!-H4$2SHvQ!1'@%4C_SHw!t@+1SQFbO1SHx!&AP$6OO3SHy!#hm&!#3|9TQ@B!'+s&Hz!#ZV6!$S44!#ZM,!#9DD!&qf-!sH9!,eWDFhQFt!#h3LSH{!ud&7IQ!,cW$FjQ1tQA{!$%;/!zM5SH|!%p`$!$R/24!y`/QBOQHvQH!/:i&!%KF3!%q&N7DQ6~Q?R!#[d&!uV:QHv!%pr1H}g04D_SH~!xq+FbQ3=Q!$Su0!v$&!$X/O!wM:8A!&2`1!#9]R!$eWL!&c`%mQ7@O3SI0!#iy3!#>HSI1!#5N0sf2!&3]%sf4Q;!+BN+At!%Ed$I!#4t7!#>^8I3f0QF|Q3Lp!$X\B!yJ&67g04F4SI4!-NC'3!'%5%!#o1%!tT&5!14X+I4Q2kQ1tg04FN!s]+!sU'6>Q3=Q1[!':s&!sd$6!14]f~Q7@!z]CI5!z]'SI7!14X&SI8Q1=!#6u&!$`i-!%x/$\!%x/$I!#[D+dO2SI:g04G0SI;Q1<f0O2SI<!#\Q$I<Q1UQI:Q!,b7$O2p+05hf1g04GZSI!t8>]!t8&>!#[V$I?!t;+@Q!t6%1O2SIAO2SIB!t9$A!t9$@!t9$SICO2SI!-kE%!sG21[!#;X%IEg04HASIFQIBQID!sO4Df!%}v$7Q1[O1SIGO2SIHO2g04HjSII!s]$BQ6<p-0QIBO2Q1K!s1%QIBO3eO3Q6:!z~'w!sv0w!s=%g04IPQ1w!'jz$O1i3X1ypB013X!sP%SIJQIAQI!&Wt&!uh%KQICQIHg04InSILQ!#>Y+!s%+U!t=0!s19U!sS&!t%$g04JT!td+K7Q1U!td&4O2i3Y1m!tf$Yi3Z1n!s1$ZSIMQI@QI@!tk'!/96+!s=$O3eQ<0QIGg04K[!{{&!s%%2k!|%$!tf82h!sv&2kf0O1O!&Uj$7!|<&I6O<SINOBO<O6f0O4QIE!#qm6!#pN~EC!#J85!$d/'@t!#<i7!'QwD!#mSV!#6w%~!&xl$IOQ!'QlL!,|L%!sg$IOQ7@!']s+7SIP!#9,B!#P$-!sH9!'Q4,!uQX1!uCU!'%l+SIQO8SIR!#|lc!#4R,!,t?$!&{X$XO2!#5\0S!'P2$wf1Q1UQIS!#3o'QB1QA!'lk%f3!'P$$wf4!#}a$3NO2SIT!#4?$U!#HKLf0!$l9$72!#5f%FO2SIVp,1SfD!%FZ,!&w<,!#p1~!#p13Wi3[3Hx!#[d$[O2i3\2HxpB013\!~-%O8!%{r&G0Q1sQ!#GO&Q!#GJ1~O1g04L@SIWQ1aQ6g!&nM$1SIX!#G\%!#[R%!#IC/9TO4!#In4>O3SIY!#In;!sE$Z!#In'IZ!#In5?!#In$AQ!&&o$1sQHXQHYO2SI[!#Iq&n!#P@$I\!uH8G~O1SI]!#Il,I^!#Il@Hc!+Tu+!#\>3CQ!#\06I_!#IlO!'5ID!'<vDH]QHl!#IlMI`!ud&AcQ!'3f%!#Qi$IO2SIa!#=S$H!/Dr$UQ;e!#OH-!#J/;Ibf0!#[00!#J%3I\QI^!#J%gNQ6~QHk!#BJC\!#J%1IcQ!#I|,G~Q3=Q!#\q0!v8&!#a>f8AQA\!#I|^!&VDM!#:'$_!#I|%d!#I|ee!#I|4Ab!#I|&!y;%!#I|$d!#Gh%f!#I|Mg!#lp%v!#aR=Q!#G:-H;Q!#FZ0H;!#FZ'SIh!#F]%Q!#FX'H@!#C8%i!#E0+H!#Ez&jO2SIk!#Ez%!sG1!#Ez+lQIFQIiQIk!sJ3!#Ee$mO2QII!sH$i!#E`&i!#E`+iQIi!#E`B!#E9'IKQIjQImQ!#E%^IMQH@QH!#DB&H!#DB+!s=$!#DB'Q!#CJ-SInQIl!#CM~!#CMK!#YK4!+I%'@C!$CH-SIo!#Cn7!#z?-@`!'FQ:!#D:|!'#Z'!$4:+Ip!#DEZp!#DE0!#3KYH8Q!#z/F!#E$,IQ!$A-e!#C@0!$3s'SIq!#C10q!#C1+!+&3$B6O2QApQ!#BoSfMQ!#Bb&!$3j&!#B_~!#B_?!s+$[!#MT$!#BR4HsQ1sQ!#@09HrO1Q!#BM%j!&~?&Ir!#BM>p!#BM6@O3SIs!#BM;!sE$!$NV+I!$NV6Ae!&AW5O4g04L`SIu!t#/2qQ6V!t&%O2SIvQC~Q2qQIvQD2!s/'4!s/'6!s/'8!s/':!s/'<!s/'>!s/'@Q2tQIvO!&sP+Iw!s1'O3SIxO4SIyeQIyQ8OQ6VQ6VQB_Q1DO2SIzQ2hO2SI{QI{Q6VQ!s7$p-0f0!sM+p-0f1g04MoSI|!/Th%6YQ1=Q2h!'&,+!&9;$f!&9;Sa!sH&GNQ!&;O4c!&T+'a!#Yi%}O3SI!&ye&<Q!&;_4cO1f<!&;_If1O2!#X%$f!#VG%]1si3^1kn200113X00012113]13^!s:%23!s:'X13Z!zw$3SJ0Q6Y!vZ%Q6Y!vU%Q8uQ5fO4Q4jO4SJ1!wu${!sN:1!sN+2!sN<9=Q1qO!#`p'O4SJ3!sS=AQ5dO4Q3=O4SJ!yo%{Q!s/+!sW6Q!t+45!sS=JQ6_!sS16!uV@p!uV+7!sN@k!sN+8!tK=l!tx49!sS=jQ5n!u~+:!u~':!|B${O1SJ;O3SJ<O3SJ=O3SJ>O3SJ?O3SJ@O3SJAO3SJBO3SJCO3SJDO3SJEO3SJFg04O:SJG!{x&!9Y{?!9J7-O1O1SJHO2SJIQJH!/2d%:=g04PKSJJ!'8$&=O2SJK!#J$f!#eL$!,MT'!#J$;!#gT-j!&_+3JL!#Ok+!t]4!&;&,!#>YU!+'J'!#zo$!v;%MO3SJ!,D,,!+&>+fO2O3SJO!#>oG!sc%JOQ?>O!+'4,JNQ!t0%P!#>}+!#=d?Q!#=I+af0!tr&QQ1!+&m%1gO2SJR!5dz$JS!#Ip'J!,|a&UQJQ!s\&T!#P2%!'hx%2sp!'hy0O:SJUQ!#6jCa!#6jS\!sH&G?Q!#6j4^O1QI9O3SJ!/OI%f7Q!#6]4^O1f7!#6]ISJW!&>W$JX!/7A-O2SJYeQ!s&'8O!}H$0QJ2QJEQ!|_+!|+&b!|+%QJJQJKQ!zC~!z&9!-Z3$JZ!z&OZ!z&+!ytV!yj%JR!5pV$J[!y`,[!y`%!yUH\!yU<JX!-tG-O2SJ]eQ!s&'!wR,3QJD!wR,1U!,it&5`O2SJ!%TZ$SJ_!{f%!$xm$Q3!,u3-J!%e-$SJaQJ^O!${o-JbQ1UQEQ!sj$!#t#'2k!#7w'1SJcg04QmSJd!#5d%JcO2SJe!#5dl6L!#5dN!u2'!#5i2f!,mP&!ua%g!$Rx'!#s6$!$R^&!uw%{!sP-h!$RW,Ji!,mP&!sB%j!$RX/J!&ZO%Jh!$R/0Jk!,mM&!s\%l!$R0/!s\%tQJ!$}r0SJm!,mM&!s\%n!$Pm+J^!$Q=-Jo!,mM&!sO%p!sO-hp!,mM-Jq!sa$D!t:$!%v6'!%{{-c!%{{/Jr!$Qz$!&%H;d!sU1s!vf,5^QJs!t_&t!vq$!s6'!%&50!s;&!&%HBe!t71!&F:%J!&A:%Jv!w70Q=IQ!sI&Q!&%=Af!s~1w!s~&x!wY&x!%&M3!sI&!&%=?g!s{1!-@3$!%&Y1!s<'!&%=>h!sn1z!sX%Jz!%&b-!s<'!sh%!&Bl%SJ{!xN&!~9+|!x3,J`!{U-a!wb&!sN'}!{T/~!wh$!sA&K0!{S1}!wB&}!wB0SK1!wE$!s['!wH1!s[%tQJ}!{R1K3!vz$!s['4!{$-a!{Q/K5!vZ$!sN'6!sN-}QJ`!sN,7!s_$!s=$!%24%!%1M%K8!%27+Ge!v#&!%1}%e!%1}&Gf!u|-K9Q7a!sC'SK:!%1x/!%0g$wQGh!%1[/SK;Q=I!%0j&SK<!%1a2!%0H%SK!$+%%K=!v/2>Q=P!sL,?!%0q+Gl!v/0@Q=T!%0W'KA!sN-nQG!&&8+KB!uX$!%0\%KC!z0'ap+078!#8@,KD!sI&EQ!&&8079!$zQ$!%9?+K!,6>$SKG!%><47:!sT4H!w30K!,x2&Q1{!s3'SKI!w>/JQ7a!sA,K!%>?:7;!t94!-BV%KMO2SKNQ1wQKM!wf2OQ=IQ!sO+P!%>E:7<!t'4Q!sZ&R!x$&R!x$2SQ=PQ!sL+T!&&d77=!s}4!0:=$!xJ0VQ=TQ!s?&SKW!%>h77>!sp4!,{2$SKYQK!&5H'SKZ!w<$!sB'[!sm3?!sm4!%?;%K]Q1DQ?xQ?yQ?zQ?{Q?|Q?}Q?~Q@0Q@1Q@2Q!,6^-!$a]~!$a]mfmQFJO1SK^Q1sQ!,}o&!#4x$SK_fu!sE&`Q1sQHTQ1wfp!sE+a!#pp5!s%;!#g&1!,{z'!,}{'!,}p+!%'l&?4O3SKbQ!&#n&!#wW0;!&$]3>zO!s|+!,2F,FM!sc'!$P94ZO3SKc!s='!,}i$_O2SKd!sf,!sC&!,3|'T!#i4+!,}15!$Cn0SKe!#i>7:_!%:3'!$dn/zQ1Df8O2SKff:!#iS+SKgf:Q?7O4f:Q@FO4!%ZK,!s+5?9!sb/!sn1hf:!$f&1:!tJ0:O2SKi!sZ/!t;$3!t{<9O2SKj!t?=k!sr3!#koC!$-z9!,z`J!zG%xO2SKl!,zB6!sF$5SO2O3!s3'ZO2SKm!+gq,SKn!#k`Y?J!tmG4tO2SKoQ6KQ!&RQ'SKp!#l~E!s=9!$itJ!#W\%!v0$KlQ7=O!+N\$SKq!&-&5<?O3SKrQKo!v90s!v9Z!#LQ@!+t9,5zO2SK!/$R&SKu!saAKt!vf0O7SKv!vf~Q!#rw1Kl!ys':!+2:%!&X~$Kw!vq6:dO3SKxQKtO3SKy!vt+!vq~!vq$11!-|J$2SKz!vv+{!,}O:=O6SK|!zL~!zL%!}V/FSQKz!y}0}!tLD!t&@m!&6u/SK~!~/[;!t7A!-'J$7!$=@,L0!t9,!w}V?T!#Zs+:d!,}[$L1!#ZkML1!~2$!sl,?T!s/&!~]%<?Q71!~W&!$?H-L2O8O8SL3!$_'&O!$sh\!,>0$O!s+$Pi3_4__x!,63$_i3`4__x9!s4$`i3a5__x1!&ej$a!#yk%B!%i_:!s%4!,~+&f!,QM'jf:!/Zc$!$t`-;Q1wf!%-+$O2!$u0+1aQ1Uf7Q3NO!#[5,!#O}'f5O2SL4f;!ss0!#HI$!,?L$wf:!#NB$L5!s~0UQ1Uf9QH?!&9$36O2SL6f<!sy7;O2SL7f@!sq-f!%,j+f7O2SL8f=!sa/!sJ$<Q1u!%lK$L7Q1wf;!,A&&L9!t''Uf9!#^?$L:Q!:Af$!s3$;O!#`:&L;!uw1!sN$Q1af;f9!v;/!s$%!tM%!s+V!#~%6!-#j93_!s+$`!s+$!:5-$!$3/&L<f0Q1wf!#YP%L!0dI$ufeO2SL>f<feflfsf!1A}&7ffffmftfAf4fkf3frf2fyp+02np+07]OE!#bk-!s+$!{W%!$yDFXi3b3H4!$B7$bi3c2r!&`W$ci3d2q!s2%di3e3H4!&_V$ei3f3H4!&_v$fi3g3H4!$wV$g!sk'h3H3!&`w$!$yg$Y!s+$Z!s+$[!s+$\!s+$!-#n%!s+$^!s+$!$z{~!$z{~!$z{~!$z{0:!#nf>JW!/FG8O2SL?eQ!s&'!#hD+4QJC!#hD'p,!+@A$I:Q3=Q<0g04SPSL!$6z&<0O2SLA!#g9%I!te%>SLB!#M^'Q!#MF1;VQAj!$Dg-!+Fze!$gUDAn!#9^@!$b,%!+R0aL!$8<08F!$h9%AuQ1tQI2!+Q^NL!%L~,p+06^!~X&4Sp+06U!/LD3!xpB!/<I1O2SLEeQ!s&&SLF!xn1BQ!s805QJA!#nF,!'zeL1Q!:U2>O1O1SL!swD!,YX-2Q!,YPBSLHQ1UQGA!#o@0Jcp,3HISQJeQJfQ=9!%z$'!#dl'GD!#:7'Q5^!%y6&O2QGE!%l_1!%yP%!#dc-!%yE$wQGF!#dc/Q=I!%yE+!#i#0!%xZ%SLI!#:P$LI!%l04!%x}2GM!%kn2L!sH3QQGP!#gm-!%w~%!zQ${Q!/-8%Q!#di%!%w#&!#df'VQ!#df/V!#`Y&GW!uy2!%vb&!#d`-Z!uy&Z!#_x/Q=I!%v:+!#_r,<!0bG%<o!un4!%v?3G^!un3\!sH3aQG`!un0!%uc$!un&!&fg&LJQ!%uq'!%u1&!%uq,!/Ru$!%uq,!%t|$O2QExO!%uq2!%u@&|Q1sQE!%ui$1!$PK/!%ui%!%u8%!%ui-F2!us%F2Q!%ui5!%u;2GbQ!%u_3o!sJ2F8p+070!uy-p!&e;'Q1DQE@Q1DQK8QK9QK:QK;QK<QK>QK?QK@QKAQKBQ!#gd$!#gG$!%qH~!%qH~!%qH7RQ!%py,!#`E14!#^D2!%VX'GuQ!-^5+!${7<!%q+D!&6}E!#Ni9!-YTG!#V#,!t6C!%qCq!#TsWIQ1DQLGO2SL!,fC$T!#OqM?T!#Oq1L!'mt&LHO2!#Oc/L!#OXa!%s13!+S6$!+1P&!#N83Uf5!&7O$!#LM'3!#Nu2wf4!,fm-6f5O3SLM!#6B%LG!sk%!#L7$!,e|+LN!#L71G!uc$SLO!#L#G!#Kg<Df0Q@O!%tJ'5f2fifuf{!&9Q-!%Dz~!%Dz~!%Dz~!%Dza!#C3CQ!#H}9PeQ!s&'!#B{+6QJ@!#B{+2<Q1aQ@!-5r%LQQG@!#A:,g04U2SLR!#A<%!#oR7!-<`q!-<A~!-<AI7bQ!%s_-!#3mGr!#3m17b!#\Z%@IQ7bO3O3SLS!#JL/O!%cHk<DQ?sQ?tQ!-<7'2<Q!-<,$!~n$?v!~n12<QLQO2SLT!~nB!#K07!#W#$!'q['!%uW'_!t3/}O2SLU!'qa,LUQ<]f=fBfCp+04S!-<\3!{IB!,T[6O2SLVeQ!s&'!{I,7QJ?!$?:3q!$?:~!$?:DpO2O3SLW!#cMNW!$?:hpO2SLX!#8m+X!$?:LLY!$?:?p!$?:-LZeQ!s&'!wR,8QJ>!wR4l!wR~!wR6!'aa'!w<G@{!w<ikO2SL!$CP+L!$CPML!$CP@k!w<0]eQ!s&'!w<,9QJ=!w<-_Q!$B^$H<!#>k%^!#83,QJd!#8-%JgQJiQJjQJkQJlQJmQJnQJoQJpQ!$>/@f>!%h;/L_!#Qa%`!%mL9?!sU1aQ!#SO-La!#Ab&1{!s3,!$->'LbQ7a!s>'SLc!%mI?@!t71d!s[&!'w1%Le!#T'/SLfQ=IQ!sL+g!%mF?A!t%1!$+a$SLi!x`%Li!$2'0LjQ=PQ!sL+k!%mF<B!s~1l!#T/%!$2++LmQ=TQ!s?&SLn!$>8;fC!sq1o!sq%L!&F<'SLp!w7$!s?%SLq!sk7D!sk/!sO&r!xx$|QJ~QK0QK1QK2QK3QK4QK5QK6Q!$;|1!#PTLKGQKJQKKQKOQKPQKSQKTQKVQKWQKZQ!$3s$!$3N~!$3N~!$3NAQK^QK_QK`Q!$2tO!#dW+!$2+3KdO3SLs!$2/&!->E4!sO%!0b^'7O1O2!,3-$Gu!#Q~+!#RX&!$2D2!xx$t!s{3Kb!s/&!,UW'@C!s/&<:!$2M1!$2O,!#Sk0!/4:'!$5;4!$4Z+~O3SLu!t3,!/39-!#T+3SLv!$3M7!$1z&!$3R6Kjf;!$1?,Lwf;Q@FO4f;!sc24Q?7!$2E%!$3Z<Kf!st/!t$1x!sy4;!$3%/;O2SLy!sZ/!$3Z;Ki!t5=z!t56!/3FL!$20[K|Q!$1PF!$/}D!$-T~!$-T<!0g+%>O2SL{!$-_&7NO3Q7gQ!$-@d!$,[<>O6SL!$,[E!$+WE!$/c[L!#Aq&SL}!sVAL{Q!-$^mL{Q7gQ!/8F'!uyD!$-[+L2O8SL~!$'I0!$'MhpB013_!s+$`!s+$ai3i5__x1!-r%$i!#Nd>!s%;!$'F'!/U/'jf;!';[$!$%V,f<Q!$&?1aQ1Uf6!$'?5L4!$&:2!$%J&!#\q4Q1Uf8Q!&,r'!se$6!$&>0!$&y&<O2SM0fA!$&y-:!sW$8f>!sW1M0Q1wf<!+9L'!sR$=f>!+{n&f=!$'5'1tQL;Q1Uf;!#Ep$M1!#GX'M1!uN2!$+7$af<!$,P$!$&ni!#^3B!$&tE3i!#Ry-SM2f0QL=Q!$&f+!-,b'f^O3p+01B!$&x$!$&s9!-El$A!82E$G!#J;-!s+$!$&xMpB213b!s+$c!s+$d!s+$e!s+$f!s+$g!sJ-!$&I~!$&I~!$&I~!$&I~W!,B:8O2SM3eQ!s&'!#O=+:QJ<!$&I3H;!$&I$QL@QLAQ!$&&=!,Wi';V!%G~,M4O!'uoN!%G~D!,V&D!,UGB!%BF%!$&=aM5!uz0!,U2'AeQ1tQI!0O[OM6!$&=+f9!}r$<!#]_$!$&7Q!,2\1O2SM7eQ!s&&SM8!x\1;QM8QBH!s8%!,2<<g04VTSM9!#UF&WQ!%%%%1QJFO3SM:O3SM;eQM;Q6<Q6@!%%=$M<QM:!#7G$M<g04W`SM=Q2Cg04XmSM>!zP$!s%|9rO1SM?!$&}@!s$ASM@Q6Og04ZGSMAQ2qQ1?QB_O1Q:IQB_Q8}!#Jz$!s<2{!s<8!0Rb'MB!sD59D!sZ1!sJ8\!s~79e!s<8d!svFs!#L2$!s<&!$|g4O3O3SMCg04[mSMDQ2`QBaQCuQ3_Q!$~bO]!sH&G!tT%!$~b0_O1QI>O3SM!17$&8!sL1@!sL&f8!$~b<O2QIxO5O7Q!zJ%FdQMFg04]?SMGp,2fxQ2CQM>QM@QMAQMC!u@&Ixp+06c!uBN^!sH&<\!uB6`O1Q<`O3SMH!uB&9!uB6`O1f9!uB=SMIQ8V!%%#$Q2!3?|%6aQ2bg04^PSMJQ8zQ2cO1SMKQ2q!yt$\!${8%!s4+!${>&!s9'u!sB,4e!sP/4f!s40g!s40h!s40i!s4+B\!s=,6R!s=+9k!s=,8^!sb/8_!s40`!s4,xg04__SMLQ1|!zR%!1JW%3!}9%MO2SMN!sT'zQ5iQ9W!uP-9H!s~-d!t40!u^08!u^08!u^08!u^08i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40rO1Q2t!}J%3!s$aSMOQ2qg04`mSMPg04b9SMQ!1Eb+MN!,7q$MPQMQQ!1PA+xQ!wU&DO2QMMO2!,8%$M!,@F%SMRQM?Q!+We$!+YZ'!+YI'!+Y8'!+Y#'!+Xn'!+X]'!+XL'CsQ!+XU13:QBr!tf%!s=0!#gx%!sB8=!s=84e!s=9f!s=9g!s=9h!s=9i!s=9j!s=86R!s=88]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9!vw98!vw98!vw98!vw98!vw98!vw98k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!+`X4!s$cSMS!t;$}Q9a!s/&D1!s8'T!s/'!sJ+Y!s/'m!s/'p!sS4pQ2tQC}!~D'T!s,%U!tB,Q!%PA'C}O2SMVQ!+ZR$!sc%9TO4SMWQ2qQ!s@0m!s@&X!s@4a!s@&Y!s@4Y!s@$!s=4S!s=&tQMVO1SMZ!tj-MT!tm&I{QB_O2SM[Q6Y!s4%QJ:Q9sO4SM\!sz$!s@/9!1U4,M]!sE48!1V]$M^!s@47Q9eO4SM_!s@46Q9\!u4&!s=/5!t8,!sB44Q9D!s=63!sY>2Q8{!s=61Q8}!vB&[!%T0,M`O!yV/9SMaQBM!#Jl&<Q6Vg04cESMbQ6@!,QZ$2SMcQ6YQ!s9,Q!s[$O4SMd!#IP%cg04dTSMe!#B@+6O!#BC%!#Dc4MI!#C1%SMfQ!,Ri&8QMdO3dQ6Pg04e[SMgQ16f0O1Q1!3+W$1!,Lz$6f2O1!,/H$!#\Q%I;!,/g$!s/%!%AO$M!+U?%!sI,!-Jk$!s/$0O2!sc&6f3O1!sA$!#t]&MiQM!$EV$6f4O1!t$$!sB&g04f!5_<&3!,,u8i3j2b!%\&$ji3k2b!#`C$k!s+$ZSMjQ!uM4MipB113j!s+$k!s+$ZSMkf0Q1<Q2aQ1SQ2`O1SMl!&'f&`!#^-&!%zb$Q2aO!%zm%QMlO2O3d!%qt%MSMm!;nb&f2Q7ZQM<QM:!s+$!#O-&!%I%$d!%I%S_!sH&GGQ!#G%4a!%Xm'_!%Xm$MnO3SMo!sQ%f:Q!#G64aO1f:!%I6JMpf0O3i3l1l!vx$lf1QM=!z:7fO7f0O6ON!21k+1sg04f]SMqQMpg04ghSMrQMaO1SMs!ym%sQ2nQ!%`q$!;q>$4i2SMtg04j@QBag04kNO2SMuQMs!#sb$vO3SMv!w]$=Q1L!,7\%Mw!,XX%!3W/5!tV%lWSMx!%_u%bQMpQMaO4!23R:!3Yz%6!3Yz&!s@%f0Q!,Uq$!uD$maSMy!uD&zO2O1g04niSM{QMp!sb$g0506SM|!sJ&}O!9wN$O!2/J%pB!2/@$!vN/QMq!y>&e!y>T`!y>'J!y>6b!y>+`!y>&~O3SN0!y>&;!y>6bO1f;!y>KN1Q!xA0!wh+!w_+g!w_8Q!wZ+cQN1!wZ@!:04%6c!wZ9N1Q!wM%QM{QN1!sP%!w;:!29NOg!tF&e!so$SN2!29QZff0Q7nQ!29G$dQ!29B-dO1Q<iQ!2904!s?%O3SN!293@dO1f=!27x5!s>$O3SN4!se3!27z@h!27z[i!}F$N5!xY1!#lG+!2cg3!{_2g!{_Tb!sH&<d!s/&N!+{}&=!s7'4!{+J6!{+=!uH3!z{0eQN6!z{5N2!zd56!zd/6!sb%!zd4!v/0h!v/T!#YW%QGR!~h6e!~h+c!~h%N7O3SN!#[L%f>!~h6eO1f>!~hL9QMs!-rT&!vb/!y8+j!~hBfQN9!~h@!3bZ%6f!~h11!w&'9!w&/9!sP%!w&2!~`Pk!t>&i!~`&:!~`[j!~`/h!~`0hO1Q<r!~`6!s?%O3SN;!~`@hO1fA!~`6!s>$O3SN<!~`Ql!~`\m!~`%=!~`L!{Q+j!{QTe!{Q'X!{Q6g!{Q+e!{Q$O3SN!{F&f@!{N6gO1f@!,/xJMs!'lp&!{K/1Lf6!uu%?Q!ux3!{K0i!ui&k!uiTf!sH&<m!s/&N!#=T%fA!s7'<!}aJ@!#4b5:!|^+4!|^'@!|^/!vH$i!|^4!u~57!u~%A!y+&n!s5%B!v2>j!v2&l!v2Tg!xu'[!xu6i!xu+g!#5H%CO3SN!t-&fB!xx6iO1fB!#5HKE!#4\?!3iI%6!3iI$SNF!w#+5!w#'E!w#/E!sS%!w#0!#4]Oo!t?&m!t?&G!#4]Zn!#4]-l!#4]/lO1Q<{!#4]5!s?%O3SNH!#4]?lO1fE!#4]5!s>$O3SNI!#4]O70!#4]Z71!#:,4!#4Z=!{K29!{<%J!sr&0!#:yAm!{H&o!{HTj!~T'v!~C'!#oZ&!#q~%QNI!zmJK!~T6!yW+f8!zS'K!zS/K!u4%!zS1!uP/n!uP%70!uPTk!sH&Ex!}r6m!}r+k!}r&LO3SNM!ur&F!}r6mO1fF!}rLN!}r?7!3n5%6!3n5$SNO!vE+9!vE'N!vE/N!sS%!vE-!}pO73!t=%71!t=&P!}pZ72!}p-70!}p/70O1Q=5!}p5!s?&O3SNQ!}p?70O1fI!}p5!s>%O3SNR!}pQ4!}p\5!}3%S!#?OL!zl&70!zl&2!zlT!#<c&F!24Z6o!zl+m!#?W%!zf&H!zf6oO1fH!#?TK!}h4P!zI+<Q!-0[,73!uITn!sH&=!#Ud%QNQ!u,&!-0l&NR!|\JT!{s/T!{1%!{s0!{^9!3qr%7!3qr$SNU!uR+=Q1S!#|k$NVg051?SNWQNW!sS%1!-=+0!wA&o!#3/%!18j'N!18j%NZO1g052GSN!33T$Ug053DSN\!33_+!{q%1O1QNXO3SN]!$?B13!tC3fJ!$X`-O1SN^Q!t,'Q!t$0@!t$&fJO3SN_!t#4!vA%SN`!&gO+!x^/!v22!x^+4!x^T!#aS%QF!$+$&N!$+`%f!#\$&N_!x^JaQMK!x^+!x1&MR!x^D!:Vw%7!sN%SNb!uR+>QNVQ!xQ+3!xQ970!xQ&c!&c$-O1!w?:!xA$!sE$cO3SNd!xADK!xA3e!xA?2O1fK!<EW$!x>6!#4H$ef0O1QN`QMjQ!#h@'dQNV!#h8&c!#h82d!#h8'NV!#h80Nf!#?e&M!sP$cQ!<jt%<!sm$dO3QNVO3SNg!2w,%NVQ1=!wQ;7!wQ&5!t~$!wN+@f0!wM,5!wM:!&gL$SNh!wMM4O1QNhO3SNi!wM7H9O1SNj!w5?4O1fM!w5>012Bf1Q2df0O6!ul;!5+%%74!ul1?!w[$!um'4!um:!38a%Nk!umM3O1QNk!u+6!z93L!z93l!v&?3O1fL!v&=!tz%!#>xP6!x_$!w/%<g054RSN!:{`T!su%,2HH!yz$!t#,!vn7!-jU%Nn!1cN/Nog0560SNpQNn!vt95O1QNnO3SNq!uy/SNr!sV$q!s9/sf0Q!&hP/!$sa1!-W}J;tQ7gQ;s!$sJ'!&g/ENt!tC&!~@%;wQ;vO3pB!&fU,Nuf0!w@%!-V}3!s\&No!vZ,g057PSNvQNp!uT%wQ!1ew$N!-[^$3!&5=&78Q!3@&%!xB$6l!t%3!$p9&N!00X%Nng058hSNx!t&&O2e!32g+Ns!%+H$Ny!uD,!$m8$!w]/6!#A<&74!xH&zO3SN{!wU/|!so$!-W33NyO2!t7$r!sF$g05:ASN}!x:0!3/M'!t_%!%BF$!sY$1}!ur$OH!{[S7!~P&6Q1SQNo!~&+NrO2O3g05;XSN~!{#%Np!#G4$g05=:SO0!s<'O2QNnQ7rQNsO1SO1O!6[>$!|Kd8!tj&7!#4<3Nz!|?/!#4/4N{!~w1SO2O3SO3Q!uA%6!uA+Q!u<%6!u<&z!u<$|!u9%SO!-d#0fO!-_$/O5g05>XSO6fO!#4R86O1fOO3SO7!}Z0O8Q1UQO!+6S-O9!}ZjB;Q7gQB:!}ZN!}W0B=QB<!}W1f!<SU%!}Q8O!#5,-NvQO6O1O2!}I%fO!}H&SO!2UA%!2rb2fQfTp+04k!'}i2!$_R&O!}Q$fOQNx!t%&O2SO;!}N-O9!}N%O<!}N:!wP$7O1!<Xl$!w8'!}:9O!'j~%O8!+#Y$N}!wm0!}5/O9!}5+O8!}5]8QNWQ!#;S$O5O1SO=!{1&O8O2!zn$QO4QO6!zl+!s5%O2fOQ7rQO9!||'p!#9D$!:LFC78O8g05@8SO>!}UT!:j$+Q!;/w'p+079!#:z66!#5X$O?!#:z/O@!#>k>8O1QO?!#=m0SOAO2SOBf0!$x\-!$Wx/!'AH-!-}i|72!'v=0!sdQ;Z!-un1!$n2D!1|''!%;'_B012ISOC!vV6!-g`$;Df5O2Q?W!%+j&U!'->$1TQ1Y!#6f/!$h'8!%:|=!s+$ISOD!+su&78!+su$OEQ3P!%_M,7!45:&4mp!56U%6o!%:z0Q7ZQ2hQ3!$\9$!&lk%!z447!z4&F!z41G!'9$'!&y:%013Z!yf2!yo7!+tPN!+sQD!+rRD!+r3D!+qlJ!$wc$;t!&}G$OHQ!&}G2O!'WCtOI!vk@vQFxQFyQFz!x-/!/]i$A3!ww/Q1[!'VxxOJ!+q5,78O2SOK!+q59!zQ,ep!5cR&m!zV%=!#:L0!uB$O!&~:%O!1Kt$eQ3_Q1@QOBO2SOMg05AXSONQ3=Q!#4~$OO6!{8/g05BnSOP!;NwF!#6w$O8SOQQ!{@,!0l5$Zg05D=SORQ6!5Uc&3GQ1a!sd%O2O4SOSQ2qQ6W!sH+!|P$45!$C#$!s>-!::B1!sC3<!sC?!9{H/!sC3!9py/!sC3!9g6/!sC3!9e#+aO4Q2tQ6W!#ZH0SOTO3SO!wV&g05ERSOV!uX&QOT!s>%!%2v8!/8$q!/=;P!#8;/!}NYSOW!#805!/<_5Aq!#5t0XO2!|jMSOYf0QOE!#7d;6o!/<B8O@O2SOZeQOZ!/<I~!/<I+!/<&J!#5s%!/;teO[!wG7!#5E&OX!#5-$!/;gQO\f0QOK!w6OQOLQAhO2SO]eQO]eO7O5QOPQOQ!#4V%3eQOMQOOO6!wP9!#KF2!$ueDFg!#AOYA!+9L$SO^!|=O!%3h%1!&:f$O_!x&f`!u{3@XQ@[!|K'f2f3O2!x#Qa!%U4$65!#7g$3bQ3ap+02=!x%$!w|1OE!=>$B!#Rl%9Q!|Z%1QOBO3O8Q!#I?i!t,&:!t,$G!#`c@9O1QOF!#_e2SObO3SOc!#S<0R!#S<0d!#`d>9O1fR!#Iu2eO2SOf!#Iu=I_!zfp!zG/!#J?S!#IYQ!/7N'!#IYfg!v:6!{&&sQ8Gf!1zM&!#IY-f4!we/!#IX\h!'|D$!-TB$T!'|G$Oi!#U<$!<~Z$W!'du&5J!#IOOfS!yW1j!#IA6SOk!#IDD!'|PO!'|1D!'{2D!'z3D!'ylPB;!#ID%l!#ID~!#ID'!'ya?HnQ!'y-3!#ID&f5!wy/!#IC|n!'y=5tQ1ufTO2SOo!z<4fp+04j!'I@$!#I:7d!#I:%p!t}$SOq!#I='fO2SOrQ!#I8%eO2SOs!#I80!#<N&j!#H_1SOtQORQOSQO!t0&Q!#Eg0d!#Eg;M4!#5/{!#<PD!#4I/!#<BZu!#<B?Q!2\C+!~A0v!#<UPw!xu%!#3u6!#E`9dO2SOxeQOxe!w@fH!w@l!~7&!#E`fy!}g6!w@$!{O$v!#E`Xz!w0&o!w0FQOp!#EZ%{eQO{!#EZ/!|v$3SO|eQOrQ!|X$!#gG$O`Q!#Al;>!t66!#AlGQOcQ!xd%1SO}QOfO3O8g05FfSO~!$9YL!:2E%7!:2E_7>!$9V-<!$9V/<!#sD'!=gk%P0!$9c5<O1QP0O!$]k?7<O1fU!$9`5!s>$O!3ndP7!:3k[7!:3kKfFQO~!wHD!4k?%7<!$$J0GQ!=_a+P1!w\X=!w\/;!w\0;!w\+9!w\&2!w\6;O1QP2O3SP!,+h-P4O1SP5!we4;O1fT!we6!s>$!weS!4m&S1LfIf!tm$6!wn&!4m3C!$+I+;!$+I9!0nr$SP7!#VY/P8!#Jg@:O1QP7O3SP!&U1/SP:O!vk$!t<$OjO1SP<!#JW>:O1fSO3SP=!#KY0O3SP>QBO!yh;!;_r%7;!yh1FQ2dQP>!$72&!yfU<QP>!yg,:!yg0!uj%!xl&P9!ul/?O1SP@O4O2SPA!yH0!uW$!sZ'=!y7/SPB!sW%CO<SP!%v>$!#re@QP>O8SP!ye:!;aZ'SPFQ2jQ!=g/&!xq,A!xq:>!xq&G!xq1H!xqA@O1QPGO3SPI!xq1JO2SPKO3SPL!$2K3Y!#>o/PMO1SPN!y7?@O1fY!#Ph1POO2SPPO3!=iX6!|X;SPQ!|[3H!|[%R!|[&!;dY5SPSO2SPTO2SPUO2f6QBOQPDQPUg05G@SPV!ytUN~!$$\%:!$$\2:!$$\$P7Q!yb$3SPW!#y9/!s5$O2fSQ!yQ$3SPXQPCf3Q6<Q1CQPCO!$<@$CQ7nQ!zF-QPA!zD$!z/%QPCO3e!sO&!sh$O3eO?!uP$EQPTf0!s1$QQPS!y|,!yi'g05H]SPYQ2CQPL!wF%QPMQPPQ!s;$!y}$!s='HQPKf!,&9E!'uC5!%nj+!&x<D!#Bw>!0DQ%:Q8;!&3d%!0f`J!/`7,!/%iRSPZ!#CH,tQC:f0O2Q8F!/%]CSP[!$&D,!0e/$55!$&D0SP\!#S97!t>'!w'-?nQ?o!%X'-@!vk`O_Q!-Kp-!v`C!+PyS!0G5?jQ!0F`H!#Tjl!ue%!#T\b!0CSASP]!x6?1tQ1Uf0!#4W$^f2O2Q:z!#Tl-f4f5!#TTX!0A^ASP_!#TT3!#57$2spQ2kf6O1f7!3~y$mp!6I=&5!#TN6f5Q2kf4!#7b$!,T8%PaeSP!'{f%QOCQ!$#Q,@!-O#&!#jX-!6Z/$!6G6&Qp+077!$#NV?!#;2%c!#;20d!#]3'SPe!$#Q3QOIQ!#yx0@O2!#yu:!tx'!v4/!t}%!#Wa6PH!#Wa$Pf!#yu/PKO2SPg!#W^%!#<A$h!#W^1!13R,2kf5!u3%iQPd!#ae$Pef6!#D7&!$%j,!yu1!#753?4Q@s!&Ti9>~Q@E!&TH>!%|J$!1?l,!%|[05Q@FO4SPj!,'s-O4!#4BeAA!#4BI!#8{EAA!#8{T!0dxbAA!0S;$Pk!0h6'!,f|'!slG<?!0V_$PlQ6~QP!3ai+!v-D!%{_U!0S&$!t3+!0'}G!'$`,!vJW!#71%5!uh0!2$`-?:Q76O3!33J/Pm!v`NP!+Q^$!xd0!#8B+!%|'_DSPn!}/61tQP^f4O2SPo!~#$af5Q1g!/Zz%Pp!0%U+AN!0h?$!,EQ%:xQANO2O!+\E&!0SK$7!,{B$PqO2f8O2Q!1?S-5f6O2SPrQ!1?1-NQ1[!%|U%!#91>!#97B!1>{%SPs!&pN/!#5]$!#8v,f3p!;wV%!#5e&;!#5e/!t{%P`QPH!#4n%f!tj%eQPgQPhO6O=QP\Q!#9'+gQ!#n|0[!#n|$P!<&u$f[p,1Sf^!#9&+!#n|PZ!#Kp0u!#8o,v!#o#-P!1py&OmQ!#iO<[O2SPx!tg3!#<#BQPM!#8l%y!#;|%z!#8o'PO2SP{!#8o&OO2SP|!#8o7PiQPu!vq&v!#8a-SP}!#8dJ!&:<'!&:3';U!,=\%!&fe<Hd!#8zD!s+%:_f2QPjO4!09[I!#32EKl!#8`lKl!#8`T!&h/:!'7rG!&2cM!#9pbKl!#9p%~!#9pR!#9b%~!#9b~!#9b&~!#9b7!#9@q?:!06I/Q0!#95MQ0!#95}Q1!}X6PoQPpQ1sQG;Q1wf5!&33&!#9+'Pq!#9+$!3X+%AKQPq!#9+38!0z;&9!sa+P!2_~$!1QL$f8!#5]/Q2!#96'Q2!#96pQ3!#RX,[!#933f^!#95+!#90;!1m6%Py!td%SQ4eQP{QP|O6O=i3m3Ha!#5R$mi3n3Ha!%XO$ni3o3Hc!'>>$oi3p2v!s2%pi3q2w!s2%qi3r2a!s2%r!#\7$f@f1g05J1f1Q2uQ2uQ6Pf0O5O2i3s2Hr!sR$!4/?$4SQ5O!+4Z,i3t4HAF!&0/$ti3u4HAF!&07$u!s:'v4HDI!sH%vi3w4HDI!sH%w!s:'x3Hms!s3$!&1P$Mi3y4__r!&4X$!+ak$xi3z4Hinv!s4$z!1N0>!2/R${3Hf!u1%{!sSE|2HR!sR$|!sRC!s+$6!sL'!1O}-127000i3}1!&6T$}i3~5Hacc!uQ%~i404Hac!uK$40i414Hsok!s4$1i423Hfb!s3$2i433Hv!s3%3i445Hpin!sk$44i454Hsc!v_$45i464Hsc!v{$46i473Ed!t-%7i482!s2&8i494Hfdd!s4$9i4:3CF!s3%:i4;3H!sN&;i4<5Hnea!vU$4<!%_#$!4eh$y!/C:/^Q7{!7%}&XO2SQ6O2SQ7O2SQ8Q1wQQ7!2+J$Q9g05KBSQ:Q7{QQ!$=B6!$=?2!1PiD!-KyD!1NO,!/`tYQ;!/\--7s!&i7,7s!/X<$H!+pZ7!'z;`!/kv$!/'X-]O1O3SQ!&F}'!u?:Q!/6u$!wN%=!'zG1Q>O4g05KcSQ?!wN&62QQ!0ny_!#9A@!4\?-!ta$!1UA'QA!#]JH!si%!#:n$Q<Q?f!2Wm-!x<@!yn$wf0!tH&B!+G2%T!um%!#83/12?f0Q7sp+06IO!0Io0!#q,%Q8QQ9O!4u+$DQ7~!t+$KQ1DQ5^f0!w7&CQ7v!$e`'!0uF%^Q7~!sE&D!s[/Q7s!s=&E!$f=3QDO2Q7uQ7~!|e&Fg05LOSQG!s9%!yzk!/{g&5X!/o~E!~P%!t]$H!yo3I!4zX$!'lc+6!2ti$!-1b2QJf7!$hK'5^QQJ!uz$QQFO3!vy's!vD,!sw%QC!'%%%}O2Q1UQ4oQ7uQ8I!t[&KO2SQL!w=2QE!sl35^Q8I!w8&M!sw3f0O2SQN!sk21UQQE!1PG$QO!sv+f0!tS&Q!2tv%!sX$!|QH!#BUD71Q<@O3SQP!'Zf+<@!-hq$QQ!wjB!{^%SQR!ur-U!1[@&QSQ!uW%1!sJ$Tf0!v1$K!v1&U!&n20Q1{QQ!2PR$Q;=!s1%!#o^3!u`2!/n7EV!#7XB!4i;D!{;FQP!#FgGQPQ6KQ!3]o,!#8pQ!#FA+!2tg+!#3_$Q!4i',!$8i$!wI%VO2Q1wQQV!'@-/!#E&9!,nM-QU!4fy83O6Q7vQQG!4x:$Q!}?6T!}?9Wf8!$rd-!|/%QW!}E%!|+,7w!}O+QK!ym,QS!}?-K!}?&X!{u4QRQ!z#$7uQ@Q!sL&Y!z#25^!t}0U!t}7!zb&Zf1!u&,UQQZ!tw%QL!tr,U!wV,@WO2SQ[!t_&!#@B-8K!4q1$Q!3<T%Q\!so&:!sA%!u4'!#>:/!'$e'X!$v{,!vj%]!#>T,Q]!+e8$L!#>Tz8!#>AI3y!+9_3Q^O4QQ?!u[&4oQQ^!#>9^!#=YV8<Q<@!#=YO!#=O,!u'$!#=O5Q]p+06M!#=O5QXQQG!z`%!|&+!}N'Q!0|A%QX!s|&Q7z!#8$&YO2SQ!<<z%!sT%!$'I$6cQQ_O3SQ`!sb&`!#Q\%fA!sH,!|$+Q]!#<H$2O3SQ!&qy%!4r\=!s]'@i!s]-b!#t?$N!4t:<ZQ!0bQ,QQa!uA$!4t:1YO1QQa!4t:&L!tC6<H!tC-c!tzL!{|+[!{|2!st-d!#4j$O!4teHZO1QQcO3SQ!&}&%Qe!/sj&Qb!yY$N!#<v'QdO3!0i`&!0\q&!/nGd!/n:41!s7&!tv/]!4sn@!%GK0QfO3SQgQ!4p8&!0\M+!0\_+!0\q'!0]''!4lX,2vQ9FQ9H!4if$Qh!s@11Q9MQ8xQ9;Q9J!#6f%iQ8zQ4oO1O2SQjO4SQk!s['!4eC,!sM%1N!'XB6!'XH&!7-c5Q!?/v$Q!>3_$5_O2SQn!/p@'Qo!4d{$Qp!t@&8[Q!sE%!&D@&!&7d+Q!0aR4!tm$QiQQm!tg$1Q!t<'rO3SQs!t&&t!t&-!sR$!t&'9\O4SQuQ9~O3SQvO3SQwO3SQxO3SQyO3SQzO3SQ{O3SQ|O3SQ}O3SQ~O3SR0O3SR1O3SR2!1?q+^!4e82AQ!4db&!0f^:_!$85%!+Skn!+SV'!%Vs1!zK$^!4ct%R!zNJR4!+SY$R5!+SY-!0hG8R4!4c`'pB!0hG3^QQf!4cZ/QgQ99QR!3{Z&:vQ;4!,Dw%!$&Y9!4MF$]fDp!-lP6!1E66Qf!4MF'Qf!4MF4!tb$!4MF-QgQ9:QR0!xC0!4MF0E!#Nn&eQ;9Q;;Q;<Q!4K+1;>Q!4Hf-nO2SR!&`z0!1@hC!y/'R5!4HfDR4!4Hf>!uZ%:!uZ1>QQ~!1't+!+Sq$3NQDVp+03!0N33!0Ya'nO!/qQ/SR7Q!4DP&Q;MQ!4=V<!ws$R!4=V1R8!sa'aQ!4502!,Jd'!xK&!&dY2!|bIR4!450NR4!450/R9!vn>>!vn1?QQ}!450/Qf!&aL,R:QR:!450/!sk%?O4eSR;!sn-EQQ|Q!45'=CQO2O2SR<QFb!0|j+;uQ!41-&!vV$!#@n1!41-,R<O1QHx!41%:I9!t,%=O!41%Ba!41%/R>!vk1MH!0z+>_QR=Q3=QJVQJVfD!|^&J!3=d$!sm$M!#X84JVO!+OK$V!0yp'!s1$!uy&<6Q<9f0QMHp+06!ux3!0w>'I:!4'{$!s>$M!y\N!4'vGR4!4'v>!xb%E!yO0QhQQ{!#S52!#y{'?m!$C]5!4&ua<@!#u?/SR?!#SpB!-Bkl<CQ6K!#s+,!$l1X!#ro/tQ4of1O2!-Br&wQ9Gf3O!$r3MQ!-BO0Q1w!#9/&H!#9/'9J!#9/6Qh!x:1kQQ!1i4/!tu,!40K3!$8+03Q@`!-wh53Q!22\$SR!1gWZ!4R>B!'0G$!2;]+RAO7SRB!#~w_!#]#1L{O3SR!4/]&SRD!ycD!4R}IQP!{/$!4&TaB!'0>7sf3Q1w!#Z+&REO2SRF!#VN'!41,&RG!#LM$!2+z$SRHQ!2,Q$6O2SRI!#x{$!22n%!4'JQ!s+$!'X7&tQ1uQ7uQGx!#I#$RJO2QR!02;$Q5^QGC!#XD$RKf7f8!#<W$8!{91!#AB&Qj!{9,M!{98k!{91pQQy!2luG!'Ji$5^QGH!t\&LQQmO2SRM!'I/$RN!3x|5Mn!%q,&RO!$D}$RPO!#|U&RO!,lb$RQ!s4$N!,qF%O2!4&qC5^QGT!tU&R!tU&!+h#%RT!tU6N!->I&SRU!tU&V!tU,U!tU&W!s4$T!tU0!4&J?5^QG]!tU&X!tU&Y!tU&Z!tU7!'MK&SR[!tU&\!tU,[!tU&]!s4$Z!tU0!4%x?5^QEz!tU&^!tU&!'S+%R`!tU7!%g}&SR!/Dg%R!,gF+R!/Dd%Rc!s4$`!tU0!4%N?5^QF9!tU&d!tU&!'Rc$SRf!tU%N!40^+N!40^%Rg!t6$f!t60!4$]?5^Q=F!t6&h!t6&i!t6&j!ue7!zB,k!ue&l!ue,k!tU&m!s4$j!tU0!2r8&!tC&!#dA%QmO!3xU%!4#P-5^Q=Y!td&n!td&!%ez$!3xZ&Ro!3@_&1{!s3,!$_;&Q7a!s;'Q!4#$4!#dI$!+cR&Rp!tX,SRq!04s$Rr!#Xs$Rr!t$&!s~&=IQ!sI&Q!3~[45^QK!#oq%Rs!sv&t!sv&!$;_%Ru!+%J3!sI&!3~925^QKM!ss&v!ss&w!,$<%!+%h/!s<'!3}r15^QKR!sf&x!sf&y!sP%Ry!sf+5^Q!s<'!s`/1{!+bc'R!{s'{!wr-!'\G$K!wi%!/uj+Q6!tj$SR|O1SR}!s<&K]!x$&Q6!td$!~C%!x$%!s3+!x$/!s;&QQ=!x$1{Q!3{=%SR!#xI%S0!wm%S!#xx$!wm0!sI%Q1w!te&2SS!#bV$!s7%{Q=l!sk&!$3r%S!+'93!sI'QR|!wb,=!yF&!wL1!s<'!sP+1{Q=t!s:%=t!w6/!s<'!w6&{!3y?&SS3!s?+=9!#a8'7E!$h_,S4!#k~+Q!w#+!sQ+F!sQ/!2tO%S6!wD0S6!wD-!s3+!wD/!s;&!wD6!2v1%SS7!vW&!2ti%S8!wD4!sI&Q!w92@!t&%SS!3sq%S!3sq4!sI&!w90@8!w97!s<'!w9/@:!s:%@:!w9/!s<'!w9+!2u$%SS!s?,!2|jN!3tF'!+5v'><!#4L&!3x;$!2uL$O2Q>=!v|1!s@&!-~R8!5^6,SS!tq'!,UJ%S!sy'!w'-!tT'!-~R6!5]B,SS!/9?%S>!w=&>!w=4!sI&!-~R5!2]4,SS?!sL%!wO1!s<'!-~R4!#r2,SS!3&v%S@!wa/!s<'!s\/!4MF2Q!+tE1Z!#tz7!+t?4!4FL%SA!+oJ,SB!wo0SB!wo'1{!s3,!{u0B!ww9!t3'!0Xg%SC!t3/!+vP%S!/9;%SE!x&5D!x&9!s}'!/;g%SF!s}/G!s}&!$Qo%SH!x55G!x56!sz'^!vV2SSI!x=8I!x=6!sj'!4HB%S!/9<,SS!6/%$QSK!xH0K!xH0!sg'!$em%SL!x-3!+<m&7!/:G$!/w~/b!w{&!/w~'!/9l$!w}$!s5/!x#-!s=,Q!4->4!4HZ%S!5eX%S!3zc0!/x1%!sK%Q!4-34!/:E%S!$X2%SNQ!+=A4!sK&!/x52!$fq$Q!+=K2!s>'!4-31!,b-%+07f!vx-!s@,!sP,g!s6+!|7$fT!$#R+SSO!|&/fU!#NM$SP!{o1P!{o/P!{o2SSQ!{r$!s>%SSR!{u5fV!s~&!/=&%ST!vz&T!{b0SSU!{e$!sL'V!{h5fW!sp&!66C%S!'{X%SX!w-0SSY!{X$!sL'Z!{[2f!#yv$SS[!{K3SS\!{N$!s?%SS]!{Q2fY!s`&!00O$QS^!s`,_!vK$!00h%S`!sZ,Z!w8/aQ!+A_~!+A_k@?Q@@Q>wQ>yfuQ!/|A-!#>b%Q=eSSbO1SScQ!+{[,!sD%SSdf}Q!sE%!>%++fxO2SSfQ1wfx!sO+gp+01F!3|30p+01AO2SSh!$qE$1A!#IH'Q!%T58!s%5!$[R1!'oV%aO2!s7&!'pb'!3zk-3yO2SSi!+|2-!'po2V!#5-$jQ>{!sJ,!si-1NQ21!sJ%kQ>|O3SSl!$\~+!sV&T!s_:!#63%m!3z_-Sk!$]|'!#sd/!$^06!'r%'!+}P'!sj&iQ?3!t}2Si!u9/!ts+!'rc4!sU&m!3}y-S!3Nd%Sn!tf:!$_TA!#`-04!'od0jf9!'od,!s2-O4!,i-1!ss79!s64!'p,$!'px8f!t:05!,#D$!tA0O!,j3w!+tE-3{O2SSo!#`h&Sp!saASoQ6KQ!$Jv'O7SS!/kVD!s=9!0'QVQ<!0'Q2Sr!#bGH!/[Y$!#cW$!$J='@bO3QS!+|J/S!+|J}K!w,,t!sVA!,$#$!4#ad!3~sP@b!$IW%QmO2SSuO3SSv!vU,?C!,#n0!tbC!%-~QrQ!3}r>?FQ?J!'rtc!#pF$!3|N+Sw!suC!3|p[?IQ!+}WG!zs@:!||$!#lH'Sx!su+!3xU2!$e;a!'tO9!%1-1!#;BF1!4;g+!#=D%R|!01H+S!#Gd%f7!#UU'!38?&!#Dy'1sQ!3v{'!#<h$!3x_-:!#[6%!'uA&4O2!+xl/!-Z\$=Q!2N+%Q!3x_$5O2f>!#=\$tQ4of8O!'s]&;f!7;o%1!39y+;O2fBO2!'uK$26O2QL9!$yD+:!#b^,f;!tU$Uf<Q1!39q,Sz!&2W%!sY%QSz!/sD$L;O2!#mY9!s+M!$grB!'sq9!%4Y0!3:E$?_Q3Lf|p+01Df}f`!3:I,gp+08!$+b&1Ef3p+01Cf2p!>f{&\p!>11&6p+03Vp+08Fp+08GOF!#nw-!s+$!zT%!'syMi4=3H45pB214=i4>3H5!$c5$>i4?2r9!s2$?i4@2q!s2%@i4A3H53!s3$Ai4B3H52!s3$Bi4C3H5!$d&$C!sk'D3H4!s`%Di4E2r8!s2$Ei4F2q!s2%Fi4G3H4!s3%Gi4H3H47!s3$Hi4I3H46!s3$I!tr'J3H44!s3$!,zC$!'v/~!'v/~!'v/~!'v/~B!3=s~!3=s~!3=sn!#xq%nO2SS{Q!3v],Qf!0$j$S!4s<%S}!#4L+!4s<%S~!s4${!#p-'!#yO3p!#yO0qQQx!$97,!3v]+5^QG!#g]%QmO2ST0f|Q?eQ?gQ!3qX,Q!#MG1<<!#MP3TQ!3qB'!#IN-ST!$Q0+!$&6[L}QRAO7ST2!#=;B!$$~E!34>C!#>#@!3pS0SuO3ST!2x#HT3Q!3pS6!$0_`sQ8GQREO2ST4QRH!%|9%!3p0'3!xD&5!#YB$T5!3p0>!$%R7!$%L$!$%6&!$%'-!%i]0!$=zMQnO!$=z:!$=[>Qq!$=[3wQ!$<}-QtQQv!$%uGRLQQrO2Q!$%5&RQQRMO!$$z@RR!sZ&!$$:%RWQRSO!$$#@RX!sZ&!$#?%R]QRYO!$#+@R^!sZ&!#~D%RcQR_O!#~1@Rd!sZ%!#}h&RgQReO!#}U@Rh!t6&!#|m%RmQRiO!#|Z1!#|T%ST6!#s4+=Y!#D@'QR!x9${!#|[&!#a#,T7Q7a!#|s'T8!#rm2!#{|%ST!1fU$QT!$$;$!#`''T:Q=I!sL,;!#rh2!#{o&T!3W`%T<!#`k0T=Q=P!sL,>!#rD+Rv!#`Y-T?Q=T!#{p'T@!#rl/!#{G%QKR!sV,AQRx!sE&!#zy&TBQ!#vr1>!#n@2!sN%C!#vr5?!$bU2TDQ!#vo-TD!#Hm&1{!s3,!t^,EQ7a!s>'STF!#vu5!t6%@!t64G!sZ&!15L%TH!wH2IQ=IQ!sL+J!wH3!t$+A!t$4!$n;%TL!wb&L!wb2MQ=PQ!sL+N!#wR/!s}+B!s}4O!wT%!x+/PQ=TQ!s?&STQ!x+0!sp+C!sp4!xF&T!xF-S!w3$!$%$%TT!sj3D!x@9UQ!#xIR!3nO&!#jq'@=Q!#jg-!3nO%O2Q@>!#sP0!s@&!#jY2!4ri%ST!$nD%T!$nD0Q=I!sI'!#jI/>!%6,%>5!#rc3!4rd'!#j-,!4r+&!#rI0!4rB'!sP'>9Q>8!#n&,!4qp'!vm%!4qX'!#w70!$yK7!#w75!$oZ$STW!#sC,TX!v]0T!4de&!|=$!s3'!ve/!s;&!#w7;!$nh$STY!t3/!,3@$ST[!w&&[!w&4!sI&!#w7;V!s}&!5>k,ST]!s}&^!|7&^!wR4!sI&!#w78W!vV2ST_!wl7!s<'!#w77!6B;$ST`!sm/a!sW%Ta!x9/!s<'!sg2!5J\%Tb!#w7;!#|^%!#w7-[Q!#w71!#|Z$O2QSA!#w,3!sB%!#w,/SC!wO%S!3}e$!#vx1!#|B$!#vx/S!05l%SF!#vk6]!#v=1!tb%!#{6%!#vk3^!sT2SJp+07_!vJ-p!#{0'!sF$L!s+$OQSQQSRQSUQSVQSYQSZQS\QS]QS_Q!#ri$!#rW~!#rWyQScQSdQSeQSg!#JO5!s%/2!+`J9!+`8+{!#n=5|O3STc!#p+G62O2STd!#p#/i!#p#3!%O,8!+av3!tB+!#oS:Td!#oS/i!-Xo%!#oLR!,n^9?9f7!#n3,!s2:!$Q>7!sg&8!sO1!#na[!,g;H!#n%,!#izY!#m8_71O3QKt!#ilM!3zjD!#hC~I!4ozG!#gn,!tP;!3zboQrO2O3STeQ!3zbR!#Rc'!%Os-!#idn!,;<4!s%,sQC[Q1wf!$?B'!#i462!%af$!#hN/tQIT!&{P$!3{C$!@`U%tQ4o!1BN$!sk$9f7!#hH39!4bW$!#it$26O2Q!4ao0QrO2Q!4aR&!4aG&QmO2O!#g~X!#grM2Df0Q63f{f_!#gM,fp+08Hp,1Sf|!#gC$Bp+01]p!>wz&np+03Np+08>p+08?O!31T/!#`I,!+\>Q4!sh$4E!s+$F!s+$G!s+$Hp!#el,p!#ee~!#ee~!#ee~!#ee~!#ee~!#ee~!#ee~QQiO2STf!}t%!#eO&!#eD$Tf!}u+!#]03t!#eD0uQ9~Q!3|`'^!3|`,!%0,3\!#Pe2!%0,$STgQT0f1f!%zm3!%B;Ud!#9:B!%B;h!#8|HQQQ!3zh0O!%B;YQ[!%B+1Q4of!vY$!-@n%Th!3z78!%B+<RJ!%Th$R!'6l1@\QTg!%8C4@]QTgO3STi!t?&i!3ytc!s+%;W!0'k/!s21!3yY_K{!#CQAz!+wAnKzQ!3xy7!3x3XQ!3vt;!|d'LU!%9T'!3vj&S!3vjI!3vO,!/b:E!{G@!$p_0:dO3STj!uy3!}b;!3,'CA!&Y_IT3!$2-,AQTj!3v|/!#n5bKQ!%Ic,!&D<$!$wy&!sA$T5Q!4f@$!sG%4!#Yz-!#@gE!}K1QRKf8f:!#n45!3w-B!#n61i!#u<%!%,2G!3w-=!#8C$u!#nM0!3w-+Q@oQ!3sG9R!%It2!%4e'\!$rI+_!#9Z6!3sG-Qg!3sG-Q@|Q!3hS,]!%6?'p+01a!%0c,!&]V0!#;@18uO2STk!1|A$!#;@1k!3hS6!td%b!td1!3hS0^!3hS29Q!3h@B!%5_-p!%5_D!3h@=!tn%f!tn1!3h@+QAJQ!3X%IC!%9v1!%9q;g!x2,e!vL8!%#h0!3X%1^!3X%2=!%9q&oQAPQARQ!3Ul4ATQAUQ!%9d^k!w'Fd!w'Bi!uM1nQ9xQAVQAXQFbQF!@]o$!3Rx/W!u5'aQ!3K|:!|82STlQ!3KT%!sc+oQAvf0QFl!%9@>!&j=7FbO!3F;&QAyQA|!%?o&!smLQFd!3B?7Qf!/|k$Tm!$'Y$!|X2m!$'8;!3B?-Qg!3B?2!%=I'!3B?$kQ!%<y$R8QTl!%;eO!3B?<!%;F?o!#|i29v!#|i/!3B?,QB0Q!3;3&B4!/W~$!%Ck$!3:Q,]!xY0!w%%;!#4M>9jO2ST!/J:$!vs3n!&}p%!u-6!#~q1!3:Q+B>Q!36['!36A4!%;#2!%Gy-`!36A%To!%;;@!36A$R3QR3!36A'R3!#<++!sz/_!36A%Tp!%;O3R3O!$yY$3!%;O'!s1$!w3'DQ!33q/To!33q$S!33q7!33NJ!yK2!,#p1!#3/<s!#3/AtO4eQ!33I$Qg!33IR!3/U+!ss$!30T'R2O3O4STqeQTqQ!33?1_QR4O!33?~!33?$Qu!s/'t!t$3!%R#'!%RT'!%Sw'QhQ!32MGTr!32M0_QR4QTrO4STseQTsQ!32H1b!32H$TtQ1SQI!%?6$1s!sI3sO2STuQ1SQGBO1O3STv!sL5BSO2STw!32:$Tx!sG6VO2STy!32+$Tz!2B~$T{O2ST|!2ja$XQBOQTvQT|f@!s1$xQT{p+06V!s4$zQ!32+$U!32+7!u:%!%S6'b!%S6S!,$?3!,$&'!32+&Tp!%RzHT}!32+5!v_%:CQT}!32+5Tw!sD,!32+4Ty!sD,!31|6T~eQT~eQB^QT}!w4&aO3SU0eQU!2n9$fQ1sQ!3,,$!3+b4^O2SU1!1KL%!4LH$SU2O2SU3!sQ/Q<\O2SU4Q1wQ<\QBrO2SU5O2SU6!sM0MHO2SU7Q1wQM!,q|%U8O2SU9!tM$!3+30ToO2SU:Q1wQTo!sS&;O2SU<!y8%U=O2SU>O2SU?O2SU@O2SUAO2SUB!3+3E51O!2F`5QC5Q!3%R0!sN3!3%R'UBQ!3%R0QC8Q!2~:25!t39=QC?!2EY05!t48lQUAQ!2zwGV!t79AQ!2w`5V!t:7U3QU!|j$U1QU2!t:2!xn%`!2w`'`p+06W!tA9CQ!2u\0`!sY=!tH&6QU?!s/$4QU5QCKQ!2sj&`Q7LQ!2rF,CNQ!2q9&`QBrQ!2o]2U9QU>!s/$7QU8!u:4QN!6UB$QN!si$U!u69SQ!2m7,N0!sU;!2m7'U=Q!2m70!2fW-!2jP1U!%qp7CYQ!2g}&!2gs1!-@X2!u\%<Q!/d&$U:QU;!tB5!2gs1b!2gs%UC!%sQ,UC!#]=$!t_:]Q!2dv0UC!s_BO!2dvBQ!2dq'c!#6~S!,5{3!,5f'4!#6~&o!#6~HUD!2dq$U!%$c%UE!2dH9UD!2dq$U!-@H%UF!sO=93O2SUG!sO&G!2dq9UD!2dq$U!$;1%UH!2dq9UD!2dq$UI!sO&IQ!2dq8UD!2dq$UJ!sO&J!%o3&!sO6[O2SUK!sO&K!2dq9UD!2dq$UL!sO&L!sx'!2dq5UMeQUMeQCjQUDQCuO2SUNeQUNQCwQ!2an'!+sVe!+s4'!2a\6a!2a\SUOeQUOQBO!2[u+c!+o;l!+nq'!2aJ&U!3I_IUPQC~O4SUQQ!2]`-cQUPQD2O4SUR!s?64O4SUS!s?5!2^:'Qo!2_6$UTO4SUU!sP?s!sP&VO4SUW!t;6:O4SUX!s?6<O4SUY!s?6>O4SUZ!s?6@O4SU[!#=^%\O2SU]O2SU^O2SU_O2SU`O2SUaO2SUb!#=c$DIQ!2_Z&QDKQ!2]F27!#7s7DMQ!2[227!#7m31!#ln,:CQUP!#]_$Uc!2[20Uc!2[2/QDPQUP!2[,-QDR!/Ya+!u]%!2ZZ%!s1%!/YS3UQeQBOQURQU!3L>$!tT'EY!#U:%!tI&EY!1Y>:|Q1{Q!26@&Ud!$D@$Ue!#7]&!&n\%!&BT&Uf!s4&5^QEc!$H9/!s+%SUg!1Z:H!/g'E!2Rb5o!+94&9<O2SU!,yV$!tz'h!2Rb@71!sc/!,aT%!u2/!1[_$!2/;&Ui!sp%!s9$!1[b$F=!ua1j!2Nu%5^Q=<!$H[$4oO2SUk!vm&l!ti'k!1Yn1!$Qq$!%/R'!vb3mQDZ!/5P'Un!s^&Ge!sl/K=!s\3o!/jI;!2Y9%XO2SUpQDbQQHQQ!uC2!2ZI05X!2Qt3U!2ZI&U!3$w+!s>$sQD|!$Q['Ut!tn'IO2Q!yF+Rx!t|3uQDZ!/2g'Uv!s\'L!uZ/Rz!s\3w!$rt>!$`]4!2R3'SUx!sE&Ux!%'9Q6Q:_O4SUy!%&pE6!s64!,v%$SUz!6%796!&vd$U{f6!$;--SU|O!1^E~@!#rjI!#|bF!,nt3@cO8O8SU!,q_C!2Si[?K!552G!sd:EI!6'R^;ZQ!7V-/!1_L+!$8te!${HKA0QUfQ?!?8d/SU~!#8Q+1Uf4!/pA$9!2TQ'?!?F$%SV!#5I&1sQA0!$z>$sQC[!54y&G;!$8f$!ss$LNO2SV1!t8/!s+8!$8+H!$xf2!'+t$<!'+t'!&?t,7=!$XB2V!+7y$SV3QR{QRzp,1SQV2!sh%!#8A5<!#8A3f2f<f`p+05Mp+073O>!#=c+!1#%~!1#%@i4!2T}'!5p[$4Ki4!2T}'!5p{$4Li4!2T}'!5qC$4Mi4!2T}'!5q{$4Ni4!2T}'!$6R$4!tW%WQ=9!2N<&!-9_+E!2bW$!2Rl'!2N,%V4O2QE[!$Vs0!sC&!/PBBb!#=;/V5!sx&6!#J1$V6!#<i/Q=IQ!sI&!-962!/Rd%SV!'j0%V7!$VW3!/S/'!/KU't!$V51!/RF&!sH,vQJ!sH,5^!/Qh'1DQJ!5Q`&!%jb&V8!$cs+G!-<f&!$cY$Ga!$C-&1{!s3,!t#'SV!/L+$!s>%SV:!$cY2L!&Us$SV;!v5&;!#B+/SV<Q=I!sL,=!$c?2<!%DF$SV!%W4%V!%W40SV?Q=P!sL,!$g9,R!/Wk/VAQ=T!%ks'VB!$b[/E!%a5%E~!sV,C!y=$!%aq%V!#4=${QG!%]&%V!/L,'!$8k&o!$bR7VF!$gl50!%X7,V!%TU%VH!w<0VH!w<-!s3+!tl,IQ7a!s>'SVJ!w<3G>!s@&!#R#%VK!w<2LQ=I!sL,M!w<3G!#GG%V!%Ql%V!%Ql0SVOQ=P!sL,P!$g;/Gf!vl%!wD/QQ=T!s?'SVR!wD0Gh!sV%Gh!sV,S!so$!s?%SV!$f_&K=!s7&U!z~'!/QO%VV!-n<,mQ!$bB'KCO2QGn!vX/W!zn$!/Q_%VX!$b8/K!#X<%K!%Yy0SVYQ=IQ!/Qq&VZ!%_'8!'SB-V!%P=%V!$sS%V!6fM1V]Q=PQ!sL+^!%_15!BJ&,SV!$aa3SV`Q=TQ!s?&SVa!%_75!,3-,SV!2Z+%VcQVb!sk,d!z'$!sB'e!se0!,3-,SV!%jj%Vg!w@&!%l`&Vh!w@,K!$f\,K[O2QKY!w@/iQ7a!/P0'Vj!w@1]!w@&]!w@2k!w@$!#Nv%Vl!w@0R!2+7%R!2Vg1VmQ=P!%lm'Vn!v9,=k!va0oQ=T!6hI'Vp!sN-pQ=!-G6+VqQ5^!6gO&SV!2Zr$tQ!$da'!5ah%Vs!$dd/EQ!$dd'@3O2Q=!1iM,SVt!$d]%!5ax%Vu!2Uk0!1iS%=!1iS0SVv!$dc%!6f0%Vw!%\`5!6f&$SV!/bC%V!/bC0SVy!$dv%!sN'z!1i>,z!v>0{!$dr%!6f>%V|!sP-}p+07I!sR,}!$dx%!6f+%V~Q1DQ>0!yE&1Uf!&f-,SW0!%\T/N!#P^$W1!yV,5^QW!7>W&Q1{!s3,!t@+W2Q7a!s>'SW3!%\T5O!s~&!%nI%W!%&8%W5!y{1W6Q=IQ!sL+7!%\T5P!sp&!6cD%W!%nQ%W!%nQ0SW:Q=PQ!sL+;!%\T2Q!sm&!5c-&!w2,W=Q=TQ!s?&SW>!%\T2R!s`&!%j\%W?!s`,@!vK$!s?%SWA!sZ,S!w8/BQ!$h{~!$h{pfm!%[p$WCQ!/Y3,!#:`$SWD!$i<$f}!/Y9$WEQ1sQ!%\3&!#BR$SW!7ez%!#Jy8!2XwN!s+/:_!1<%/!s2:O4SWG!$Il[St!+97$W!#PBD!s=9!2XUVFSQKoO3SWI!$eh4!2UrjQ!2SQ/82!2SQ'{!#F}$WJf{!#yA%82!$^5-6Cp+07i!19Q_!$]y~!$]y~!$]y~!$]y~!$]yc!#h=79=O2SWK!#fr0WK!1;13UP!2U4/!2T~-cQUPQ!2Tp&!s1%!#h=4R!#h=$SQUaQ!2Tp8M~!&4H&WL!%C@$WMO2SWN!tc'L!2E/+SWO!#k+%FiQ!2Pz,b!3'Y'+06b!$%|&3p+06Y!$B/1W!4un&FuQ!2GZ0bO2SWQ!'ZT9!s|+!;]\$!s0$W!t-%=!t-/!w39AO2SWR!uT&!045+WR!2GZ/WT!#lP'!2GZ,!2GL-!w9$!2G>&!s1%!w95S!w9%UQU`Q!1c=45^QG!%3H%WU!%@u$W!3G|%W!3G|1WW!#lq9UeQ!#k{J!2G7?!2+B&!wH'n!2G7-F!2DO1!#jX,!&0W%!#=]$!%-U%!s[%WX!#jU45^QG!%ZJ$SWY!#j`:QDZQ!#PO%!sc&VG!sq/Gd!sV3|!vA$Y!va&Z!#mn-WZ!#mn45^Q=A!u-%Qm!#mc8!2Hy:UpQUqQUrQ!#jV$!%>[%!t+&=Y!#jS/!2Jd5!&;w%!sH&KF!uM%K!3LM/!#jBN!5z+'T!/nv%!'qQ;!#j?>bO4f6QUz!#j7=U{O4SW[!$~e'Uy!#ih-SW\O4SW]!#>]D!#g|D!#iA\Sv!#iA2!1f1]L}!#hrH!$zxD@bQ<@!-_#$!&QL'!#jW]o!#jW_!#iq4SW^!#iv~!#iv8?VQUfQC!1Tv/SW_!#5w'f5!$oP%Q!#ib-?Xf8O2SW`!#Mz+!6^n&U!%e?%!$@k$G;f;O2!sY&!11]&!s~$6!#6U%!}#0!s+=!#j3X!#i~$Vc!$}m%wQ7uQVc!#wh$Wa!u$%WaQRvQK!1in$VcQ5^QRw!#iZ&9fTfU!'^M$K!$[1-!1i\~!1i\D4!sn$4!sn$4!sn%WQ=9Q!#:R%!-{E/5^QGO!#6a+SW!&4,&!#hw$Wb!#;,%cO!#Rf$!s6%!#i#0!s;&!#i#55^Q<!#_\%W!&O@%W!&O@%W!2=V%Wf!#7}/Q=IQ!sI&!#hw2!&TW&W!36d%Wg!#hw3!sI&!-zf25^QG!&NB,SW!$$`&!#i:/!s<'!-zX15^QGZ!sc/!&PA$QWi!sc+5^Q!s<&SWj!s`0<o!s`/k!sJ&lQ1DQV8QV9QV:QV<QV=QV?QV@QVAQVBQVCQ!#fq$!#ff$VFQVIQVJQVLQVMQVOQVPQVQQVRQVSQ!#b}$!#br$VVQVWQVXQVYQVZQV]QV^QV`QVaQVdQ!#_G$!#_&$VhQViQVjQVkQVlQVmQVnQVoQVpQVqQ!#\S-VsQVtQVuQVvQVwQVyQVzQV{QV|QV}Q!#Y_-W0QW2QW3QW6QW7QW:QW;QW=QW>QW@Q!#Uq$!#U_~!#U_sQWCQ!#UF&QWEQ!#U,0Q!#>5C!0,<5!%=V'TO3SWm!s='N!s=$j!%?4%!s:$!2@~-!&-T$SW!&-['!#>}V!s</?7!#>U-!#>a0o!s71!#?Q<yO4!%?57@F!t'2!#@G%!#WI,O4SW!0|WZSp!#>0G!&';[St!#=SH!#XN`!&%{$!#X@,SW!&/[C!2bQE!tA?!6{3$!%~x+W!%A;+!2D?+!#?Fo!%~W;sQG;f6!%<+-!-so&Q6f5O2f7!#eA-sQ!$%m$9!/Py17!%~5-5`f4!%<e0SWtQLM!%=C$2!#It&Uf6!#N`+!#?Dvf0QWJQ1wf!&XJ$ftf{fuf_fff|f3fz!%;V,Xp+07h!$%Q-!#\G~!#\G~!#\G~!#\G~!#\G~!#\GMQnO2SWu!#VH1u!#\G6QoO!1^f4UT!2<d-!$Ei$T!sB-SWv!#XM'Wv!#XM5U!#XM$WQU_!#XM+W!&oP+WU!%:E$!#Vy$Q!%/8/!2G=>!#9-52!s652O!&A?1!#i4[@c!1pZH!%0cM@b!5c+5!#RBDT!%/i-!%9jVG!+M&$DQRGQThO3!#M1+!%,o%2!#4S?!2HX%7uQUd!#L?%w!#L?%wQWdf<f=!2HI9!#7X/!'$,,!%|AD!&~]D!&}zl!%PE$!2HLb!#:D7RFQRHQ!&}=,!{a+!#8kK!&}=5Ww!wB$!$_D$!wG%p+04W!&}#0!~}9iO2SWx!#Sp&!}I&x!tf,!~}-s!~}7V!~}>VO3SWy!~},y!~}6W!~}%XQU^QBOQH1QH!#ccI|Q!26b%!uJ&HN!#`t1!/Ml%!#_h2!$Q@WUiQUjQUlQUmQUnQ!$N$=!#aT-UtQUuQUvQ!$K|R@!$K|'W!1:&&Wz!$K|IWo!#G=5f1Q!#`%~!#`%F!%ZB%!%^-$!2Gf01:O2SW!/>j$SW|!+'X&W}!#`[m!tpFW!/=R'W~!#I~0!#^^&!#^\~!#^\0!#^G,!#30$G|!%%5&!#^O,W`Q!$I6$!$I+%C[f<O2Q!$Hy{3PQV3Q1wfR!2HA$R!$HS/Q!$HN1fR!,lY-!}C$f2fEfU!$HM%!$HH~!$HHLp!#]m74!sn$!$G_'H:QH=QH>QHBQHCQHFQHGQHJQHKQHLQ!2D?$!2Cq$!#Yr~!#Yr~!#Yr~!#Yr~!#Yrs!}F3!2Dm?!s+%:c!$/X182!2Dz3!$/_F!$/@~H!wm$}!#Up1!#6KY!2DzBW!/LJ0SX0!#6K,!2D7lQ!2B_/p+01IO2SX1QWJf{!s5$p!%gO2Lp+06C!$0@~!$0@~!$0@~!$0@~!$0@~!$0@ZlO2SX2!#Rw0X2!#Rw6!2DK-!2D=-cQUPQ!2D/&!s1%!#F_4X!#F_$YQU]QBO!1gP$!$-q%H^Q!2?L&!2?B/53!$/K1X3!sX'mQ!25jI!$/=,!$/8FjO2SX!6+Q$SX!8uv'QX4!25j/X6!v1+!25j,!25\-!v1%u!v1,!25N5UY!v1%ZQU\Q!1j^$WNQWO!#@Q$!1lr4cQ1SQWM!%C=&6OO3SX7!#V+&QH{Q!21y&!$3124!uo/!wD$vQX7QH}!1eR+cQWMQ3=Q!$3N'I1QI3f0QWQ!2+I%!$4-?Q!2%e;I}!-/b-SX8!1am1X8!2%I/m!1aj-<k!1aj$X9Q!1`}'<k!+Uq$X:O2SX!#zy%!sG2!1aj'X<QIFQX9QX;!sJ3IGO2SX=!1aj$X9QX9!1aj%X9O!1aj&!s=$!1ajNX:QX=!1ajb<kQ<k!0Qn&kO!-8<&!s=$!1aj8QX<!$zj2Eg!#xb$X!4Y~$uQEg!$0_-5^QEn!$GV%!#G8-SX?!1bM_!#P-i!v^6!#rV4!2=T+X@!$2+6!2=T&SXA!sE&!s/,@!#PS-!#PW5?6f1Q!$t$F!#P8D!1~}D!$-`:;Q:lO7SXB!sgZ72!3d$$X!1t^+!1~C$!#n?~!#n?'U~!~m/f1QAr!~c+Df2!~b$!,G<$XD!1bT+G<Q!4F^$!#O0'!#ms$!%7G,t!+fV$!s>%AK!~G%E!#OPp!#OJ'R{QRz!$pg'!2#F$KO2SXFp,1Sf2fI!$pR/!#9Y,!#O0~!#O0P!1d/BWT!#9g>SO1Q!2#F:cQ!$C\$!1cw'!2#8-!sC$!2#&&!s1%!#;J4Z!#;J$[!%A~%!1~w$!1eb4cQ!1~d/XG!#;='I`Q!1{/153!1{/7XGQ!1yc-c!1yc%!#?:'IeQ!1u\7!#?l2!#;1%!1u9$mf1Q!1qg4X>Q!#6F~!#6Fq!s/%Hc!1r0/XH!sP&Io!s/3XH!#6;A!#_l1!%{7-!%+g6W[f6QW\!#nRFU!/t`w!#_x-71Q!#__+X!7:P0!slA!1s3-XI!1s3gW~Q!#P@/!sd:!#8oD!#8P-Q!$#k~!$#k1W_!#8R1!#`L'SXJ!#8R0J!1t$0!78P%!%GC+G!0ud%sQA0f;O2Q!#8Az!#`[&QV2Q!#84,!#`;'!#81~!#81{X6!#6V:1SQX5O1Q!1u&:!#81$!1u&,!1tt-!#81$t!#81+!1tf5U[!1tf8Q!1ta'!sl$!1sf$!1tV=UT!s/'VQ!1sz/XKO4SXLeQXLQ!/i{$!1sd@!1csD!-|Xn!1s=6h!1s=]!1s3QXMQ!1rl'!1rM'!1r%'!1qbFQnQ!1oh1XN!sS=iQQm!sS1OQJ@O3SXPO3SXQO3SXRO3SXSO3SXTO3SXUQ!1hOF!1x;e!1wq'!1h:6c!1h:NXV!%K_$XW!1h:1XXeQ!s&'!zJ%XMQJ2QXTQ!1dU=XW!1dU1XYeQ!s&'!sm,3QXS!0H'5V!3rY$!+@h'!0H$[!1Z$&!$KC'D}Q!$K0-!1Z:%O2QJ!8_N0!s@'!%4~Bj!%4~/X!%5x%X!&dt%X[!$K,3!sI&!$K,2!4vt%SX!%%r%X\!$K,3!sI&!1]|?l!t]1]!$K86!s<'!1]|>m!sn1!0vE%X^!$KC-!s<'!sh9n!%<L3Q!0FgOT6QT7QT8QT:QT;QT=QT>QT?QT@Q!&tP'!&tE$TCQTEQTFQTIQTJQTMQTNQTPQTQQTSQ!&oO$!&o,%9Q!'lN%SX_!$|{+S!7a|0S!7a|'S6!$=m,X`Q7a!sC'SX!4a%0S!8`t%S!8`t0SXbQ=I!'lE'Xc!$|T/@!$>\%@6!$|?0XdQ=P!7cF'Xe!$|?/!7bQ&!$|5,XfQ=T!s?'SXg!sV,@:Q@9!sN,h!sg$!7bi%Xi!ur$:!v7&1UQ>1!&iW1SXj!&nb/>!&kP-Xk!vT0Xk!vT'1{!s3,!tJ,lQ7a!s>'SXm!&n[;!:c_$!t6/!9%G%Xo!|b&o!w%2p!|e$!sL'q!&n^;O!t$4!-^s$SXs!}&&s!wN2tQ=PQ!sL+u!&na8P!s}4v!wh5w!}/$!s?%SXx!&ng8Q!sp4!4a}$QX!'yE'SXz!w3$!4b>%X{!sj3R!sj2!sN&|Q!%1/'!&t9$SX}!%1//T!x;&!&nm'!&t8$O2QT!1#f,SX~!%19%!&tW%Y0!%19/TY!wj%T!&pA$!vh+Y1!%19%!&t%%Y!&ny0T!#5K%T!%8?1Y3!%1+%!&sa%Y4!&o#2!&r~%!w1-Y5!%16%!:M1%Y6!sZ,T`p+07!1_f+Y7!sm&!&s%%Y8!sL$bQ!#{a~!#{a~!#{aPp+01F!%+~$Y9Q1sQ!'a_,!#:U$SY:p+01N!sK&;Q1sQX!%}G%1I!sK+<!$WGA!s%/!1\r9!$B}04!s<8:QKi!1Zp0!$Ua3!sQ,!1]6%!s=%Kg!7i_2!$DV9:QKh!']z,!s=-k!#IY%!%YmX!'WdJ!1[l>[O2O3Q!1[a0Y=!#e`Z!1[aG2]O2SY>Q!1[a/Y?!$WM~!u}%!1[H,KrQY>!uj0@!#Y$v!'b$-5!~k$A!#XrGYAQ!1[71YB!v<~!v<$!1Zk,KxQYAO3SYC!$+#b!v<L6\O2SYD!x}+EQ!1Z=~!1Z=8YD!y$0F!sk+!1V/tpB!0Q`2!#[n-Q!1Od%p+01!47-%Y!3ji$uf}O2SYHf?f}p!0KO&Lf>!#yj%8C!CM{$Fp+01MfDf4p+01D!'WC$K!$-U$Rp!@:U%8:!1O|`pB!$-U1>i4P3H5!'W;$Pi4Q3r!53=$4Qi4R3q!s3&Ri4S3H5!%\>$Si4T3H5!%\^$Ti4U3H5!%\~$U!sm'V3H5!'V6$!#Zm$?!s+$!t}$4A!s+$B!s+$!'Wa%!s+$D!s+$!$06~!$06~!$06~!$06~!$06R!0H[?XV!1Q^;YIeQ!s&'!#UM+4QXR!0N;3X8Q!0N;6QLCQ!1Mh2!4mU&4Xp+06Z!0JWNXV!1Mh6YJeQ!s&&SYK!tx1QQ!s8/XNQXP!#WY+LGQ!1K|$Wc!#WY2!1K|2!$zO&!#W2'W!2-i&!${<%!0vA&QWf!${11e!#W24!$z-$wQWg!#Va3!$z-'!#Va0!$y`%SY!%70%YL!#Va3!$z'3Wj!$zM2i!sH3lQWk!#Um-!$yf%Q!#K_$!+P/%Q!%\i%!%cy$!%`m+LJ!uy&!%`P$!%cY%O2QV;!uy1!s@&!%`B/!%ce$wQV>!$'}/Q=I!%cb&!%`12!%cQ&Y!,P,%Y!8>=4!sI&!%_S+VD!uy2!%d#&!sH,EQG6!uy/!%cw%!uy&!%:c&!uy%!%b^%!%ga,>!uy0!%b>%O2QVK!uy1!s@&!uy1N!uy&N!uy4!%bG%!%c+3!%%P%Y!%c+%Y!+5r3!%bj'!uW,T!uy2!%b\&!sH,UQK=!uy/!%bT%!uy&Gk!uy/!%b#%!%^B,D!#VI/!%aj%O2QK!1Tm1!s@&!#V;/!%ad$wQV\!#Un/Q=I!%aa&!#Uh2!%a6&Y!9Nq%YO!uy4V!'D?2Ve!uy2!%a6%!sH-gQV!+8S-Q!%a5%!sB$!uq'!%`X%!uq-\!uq1!u;'QK]!uq2\!uq5!%`Z$wQR~!uq4!9J]&!uq/=!'Wo%=l!uf4!9Ii&!uD,r!uf2!9I%&!%`}+tQ=s!uf/!9HA&1DQS!0~r$9p!%`;'!#Vk/F!#Vk2F!#Vk&=!1TZ3!sB&!#Ve/!%`4$wQV!4KM6!9G]&!57\/{!up&{!up3p!9G6+!#U}'V~!ur1p!9Fi+!sJ+>0p+07J!uv-p!9FF+!{[$p!9F@,!$S0~!$S0~!$S0UQ!#UI4!'FT2!'Dn&!1#X'!+5t+4O3!%,s2:TO3Q!%,Z3!sy2!1&o4!%-q'R!sy+!%-w'!1U}'?kQ!+690!'Eg<!%+gD!+2]D!%+K^!0~5F!%'RD!+utD!%'tD!%'G,!1TW-!#N+bQ!#[u5!,iI+!#;Z%!%&s&!$;0$!#Ae&tQ!'?w$5O!'?w&7!8<<$wf7!%&b%sQ!1TT'7Q1qO2SY!+k`+Y!;G4-!1TII!$&sOf0!%&o=Sp!8y7%7i!8;4_!$V{~!$V{~!$V{~!$V{~!$V{d!#KoB!'rf7O2SYQeQ!s&'!#K_+O!1VL2LQQWb!#|2-!1V<3!|y,!'y|O!'y]~!'y]I!1Uo$!'yOI!#[}$T3!1Uo'!1UV3!'2K_!'yO12<QT!$Xv+T!4_X,Q!1U==!$}g7!$Zn$7uQE_Q5X!&]|&RRf=!7\=$X!'yZ3!ygB!'2?6O2SYReQ!s&'!#RZ+7QJ?Q!1Q,=XW!1Q,1YSeQ!s&'!sm,8QJ>QL!$+Y@!1M^/YTeQ!s&'!sm,!1M^6!1MScL`QLbQLcQLfQLgQLjQLkQLmQLnQLpQ!1HT$!1H1R!$$HvX_QX`QXaQXbQXcQXdQXeQXfQXgQXhQ!#}a-XjQXlQXmQXpQXqQXtQXuQXwQXxQXzQ!#y#$!#x]$X}QX~QY0QY1QY2QY3QY4QY5QY6QY7Q!#ub~!#ub~!#ubYQY9QY:QY;Q!#t|O1DQ!1FL9!#sG0;!s<:Ly!1DG0!%Kb9?7!1Dx1!1Fz/Lw!%|80!#u4;;QLx!+T09?9!1F&:f;QLz!#uSH!#t<[K|Q!#s\F!#rXD!#q2~!$M/3!1Em'Kt!1Eb2!#qEdYEQ!1EGF!#oa,!w9R!'i&G!'LWktQ7g!+UL+!#J_+!1DK~!1DK,!s+$!1DB/QM2f0QYGQ!#qX2!'MM4fh!'ML'p+01Z!#qz$!#quH!'au$Yp+03K!1>~j!#qz&!s+$P!s+$!sn$4!sn$4!sn$4!sn$!#qP&!s+$!#qI~!#qI~!#qI~!#qI~!#qI~!#qIG!1@^9YUeQ!s&'!#B=+!1@^NQM5Q!1<t:X!#qCR!1<t4YVeQ!s&&SYW!tr1;QYW!1<t%XM!';g<!0lg+XV!$O6&1QXUO3SYXO3SYYeQYYQ6<QM<QYX!#V6$M<!0j|1g05M8SYZ!0r=8!$N5L!0^b<!17e6d!17eCXKO5O7Q!u@%[dQY[Q!17`3!u+%!t~%XKp!0ZW$!u$L!0][3!0]9'!17K6e!17KAY\!17K5fQ2bQMJQMKQMOQ!104$!0}|FQo!s/'sQ!0}E2MVQ!0}%'!0|p'!0|_4!,j%$!0|_3!,kD$4Q!0|W5M[Q!0|;'!0{}'!0{l'!0{[4XO!0{[7XN!0{$,!0zB3Y]QTr!|:'<Q!0z,3!sF$O4SY^!zn&cQ!0z$1!zi;Y\!yL&SY_Q!0z$+Y^!0z$$Q!0v>5YX!0v>5i!$VpS!{X'GUQ!yN08!xq$!0C8'd!0C80!0v86f!0v8NY`!'JF&!0v36!vE%Y_!0v36QMqQY`QMrQY]O1SYa!0v%7QMtQMuQY!,y&$2vO3SYbQ1KQ!0q'-k!0QFAgQY`QY]!0Wc<!Cv{%6g!/,q0!0iE&Y`QMy!tu&cO2!0>G$Y`!sX%M|!s@&dO!0uPN!0a;e!0`t'!0u-6g!0u-NYeQ!wF0!w%5l!w%BhQYe!w%@!B~p%6h!w%:eQ!vy-e!sy&!vq9Q!0P{CNF!0[SZk!0[S-i!0[S/iO1QNC!/26%N!+Gl,!#>,$!0[>/i!0tW9i!0tW%Yf!se3!0hu@!=HDV!0bc2!va%!vc&!0tK?!0bxe!0bV'!0tK&Yf!zIJg!zI=!0e,AYg!z@5!0bf,!z%+g!z%/!0np$!z%5!v/0m!v/T!s1&QG_!}R1!y`$j!#75'h!#750!0tE6j!0tENYhQYa!0tE,!v\+!0nu'o!~#BkQYh!~#@!D&i%6k!~#1!0tE&Yh!v|/h!sy&!v|1!}wFO!}w[o!}w/m!}w0mO1QNL!}w'M!}w@m!0sn9m!0sn%Yi!}wP7!=M5[7!-sb$Yj!~'L!zt+!0eUn!0sO6l!0sONYa!0sO,!zU+N?Q!uP3Q!0eFy!0d|'!0sF&Yi!|bJk!#3]5!0dQ+!0sF&Yk!{_/k!u4%!{_3!uu3!0s=%73!}LBo!u~&1!u~Tl!u~'!-801!{x$n!#47'l!#470!0s46n!0s4NYl!#3K>7!D3x%6o!#3K0!0s1&Yl!vj/l!sP%!vj0!#3IEU!/UMZ3!/Po-1!/J-/!0^q$!#3I&]!#3I>71!0rZ8!s>%O3SYm!#3IP!=SF[7!@0TQ!z_/JQ!0hG2!zV/72!0`,u!0rH&Ym!z%Jn!}V6!0a~+!0rH&Yn!yj/n!u4%!yj1!uP/3!uP&5!uPS7!0h-&E!#62&N!#NZ%!0q~672!0q~NYo!ua6!0b5+!0qd&Yo!ua/!{,$3!ua/Q!0qdN!@+a%7!@+a$SYp!|e[7!|e/5!|e0!0X1$Q!|S65!0q=95!0q=%Yq!|SQ!@,\[7!@,\P!y^+5!y^&7!y^T!-A<&=!-AV&Ni!y^&!0pv574!0pvN!y[4Yp!y[+!0pv08!u,T!'o3&=!s[&QNq!u,&!0pv&Yq!{TJr!{,/r!zC%!{,0!zp9!D?y%7!D?y$SYs!uR+=!0k>/!0Vj7!%[7,O1QO2O3Q!0oR@6!0oR%YtO!0c#8SYu!0oR7!tf0!w:/9!w:T!'cG&=K!w:'!7IT&!'\?&Yt!w:Jv!0oR,Yv!vE%!0oRE!=Zh%78!#=g0!0oO0!;?~4!/Ho$!8{#%Yw!wD2!/\x=7O1QYwO!0g;4!0o+@7!0o+KYuQNfQ!0mtH!@/m%7:!us1!0mt/:!ur4OF!z'3bO3Q!0m,@9!0m,f;!t}&9!t}1!0m,09!t~5?!t~3BO3Q!0l%@8!0l%C6!#9=R;!vl$!v'%!0bWe<!sz,QP8QNpQP7QP:QP?f!0`5&NtQ!0i/&:p!0^\:P8!ux$!0hq&P!=/s$!0hq6!u2$1O!0hq9P!%3g%P7Q!0hl8P?!'Ll$Y!,'B$K!s='4!0]~8YxO2!sF$:!0]~'!/i>-!-j@-P!,tA&!sT$1}O!0]~X<QP;QPW!wcg=!zK&<!zK4P2!0WT/!#323P!z24SYy!/e[%;!/e[2;!/e[%2QP5O4O3SYzQO5Q!0fl<;!0fl%Y!0hJ/SY|Q1UQY!0lq-Y}f0Q!0dBA50!&Ab1!0c|/Y}!x^&~!x^0!/x{5!0c|EY~!xN%Y|!x|+!t}/!x|/Y}!x|+Y|!x|]=QNWQYyQ!0ct'Y|!#7N$~QYz!/ia/!s5$!0ct&Y}O1!0ct+8!0ctF=!0AVlp!,4g$!#:H4;!#:H$Z0!/\9/Z!#:I?=O1QZ0!#5[0SZ2O2SZ3!#3j'!/^M0=!+/I$Z4!/^P1!=cr&52p!>i-%74!/^PV!,UP$SZ5!u=16!0^x<!/^M4=O2SZ7!'&z9!tx+!07%%!u&'74!/Lb7Z1!%uo$Z!:n`$!/L_&Z3O2SZ9!/L_%!vQ%:!0707!u1,!070%!07,+!t&$!07,0!s9%!uN&WQOYf0QZ4!w/<74!+HJ8Z!x7$;eQZ;!#85&O[QO\f0Q!v7$!stLQZ8!00M$Z<eQZ<!00M-!v8%3eQZ9Q!ur$!t6&!00J=B!t8$!0K8Y>Q!uO%1QZ3!0K8u?!t,$6!#Cb@>O1QZ5!#>t4SZ=Q!0Jr@>!0Jr5Z>O2SZ!#=d+!/VB0!09?4!?3g$O!|e;!0ES&!/UR:!06-5kp+04o!%kU$!{d1!0?[+Z?O2SZ@!{Q'!u&$A!{Q/!0?@LQOuQ!0;n<53!z=2!0;b/QOyQ!08H<!sb5!08=-|eQZ@Q!u+$!zcEC!su6!08/HZ=QO}QZ?!z\%!07zM!@;w%7!@;w_7C!#Wl-A!#Wl/AO1QPc!0375!s?%O!07m@A!07m9A!07mV!@=8[7!@=8K!07mH!=mu%7!=mu%!07YYB!w;/@!w;0!0,i$!00<&I!w%@@!0719@!071V!=n|S!07$'E!07$L@!#S89=!#=W%B!#G+@!zC/?O1QZBO3SZC!#NM3!06o@?!06o%ZD!#784EQ!06o<!?:>%7@!#Pv0FQ2dQZE!#VO&!x|UAQZE!x},?!x}0!u\%!xR&Z!,L],O1SZFO4O2SZG!y'0?!06l,Z!$'\/SZH!sW%IO<SZ!-Pr$!06lAZEO8SZK!yH9!?;{'SZL!06l8F!x]:C!x]&M!#C60N!x`AEO1QZ!#V+1SZOO2SZPO3SZQQ!06F@E!06F5ZRO2SZS!06FQZT!{p1!06=&!?>K5SZUO2SZVO2SZW!06=&ZJQZWQ!068Q!y=$!068'?!#O[2?!#O[$ZBQ!y-$3SZX!#KU/!s5$O2fSQ!xu$3SZYQZI!068'ZIO!068,!yj-QZG!yh$!yS%QZI!068+!sh$!068'ZKQZV!068$ZTQZU!yH,!y5+!063$ZQ!063+ZS!063+F!s=&ZNQZP!063&QPZQ!02p6:!02p1Z!#IO&P]Q!0'}L!#K?$6!sw%!#@Z0PaeSZ[!#L=7E!0'd6Ep!#G;%:p+05Vp+07<!#L:VD!,zd-!|#&\!/qp+Z]!#L:EE!0'a<!tu+!up-!tz%!#L77N!#L7%^!#L70PO2SZ_!#Cd&!}9$`!/qp:Z!%^c%Z]!0'S4QPnQ!/vt2!tp$!/vt3I!tx-!&RH/!t7'`QZ!%8h%Z^!/vt&Z_QZ`O6O=QZZQ!x;,!#GX/!/vj5!x0%!x';!/v+B!/uz4!y|?!/ud'ZSO2SZa!vr'RO2SZb!vr/!/uA&QQ1Q!/h8G!vQ%!vL2Q4eQZaQZbO6O=!wQ$!5F@$!5F;$o!s+$p!s+$q!s+$rQ!/fu0pB213t!s+$u!s2-v!s+$w!s2-!/fN%!s2$!/fF%!s+$!/f>C!sL${!sLH!/f1c!tl$}!s+$~pB21!3yw$!3y>$!3yQ$!3yd$!-#;%!%Q,$!%PJ$!%P]$!%Pp$!+,{$:!s+$;i4W3Hsh!s3$Wi4X5Hfa!:x<$4Xi4Y!s5$'!s5$Yi4Z!s5$!t8%Zi4[2Hq!s2$[i4\4Hf!/ef%\f0O1n200212B!u9%2!uB$!s'$i4]2b!u/%!$]e$!?ZQO6!@;O%6!@;O,SZc!#@VT6S!$9a-Q!#@U-6Q!$0g'O!#>9%d!#Jv4!sL$Zd!#Jv@6QO1g05N^Q7mO1SZe!$:35!sn$e!#G#Q6!@=+[6!@=+9SZf!#K,4O2SZgeQZge!wk9!w@\!=z%$Q!w&$p!8MP$O<Q!tQ9ei4^4P15!zE%^i4_4Hdd!yY%_i4`3H!/mH%`i4a6EX250!{g%ai4b5EX2!7e[$4bi4c3CFl!s3$c!}I$<i4d3Cfd!zv$d!,C^P!:z\;4e3Cf!t-$4e!sS?!,Fm'<i4f3H!|L&f!tTQ!:{^;4g3DCc!ub$gi4h3_H6!t-$hi4i3_H5!s3$ii4j4HROD!s4$j!tIC!tC+!,H99i4k3_H4!ss$k!u>H8!sLH:!sLH!,IZn>!x#Ci4l3TD1!ua$li4m3TL!s3%m!s`+0!s`;n3AM7!sS$ni4o3AM!w`%o!s`?!v}%p3AM!x$%p!sSEq3AM!wR%q!sSEr3AM3!sS$r!{GEs3AM!}U$4s!sSEt3AM!v9%t!sSEu3AM!s3$4u!{HEv3A0!#;C$vi4w3Wao!s3$wi4x4Wlb!/z$$xi4y3Ww!s3%yi4z3US!#;N$zi4{4L10!vB%{i4|4L13!wR%!#=BCi4}4L11!u|%}!sTE~4L12!uP%~!sTD504L17!tX$50!vSD513L8!s3$51!t%E23L4!sS%2!sSE33L3!uY$53!sSE43L9!u&%4!sSE53L88!sS$5!sSE64L20!sT%6!sTE72L!uW%7!vYE82L!s~%8!s~E94L2!s4%59!sTE:3L2!yp$5:!sSE;3L5!vY%;!sSE<3L1!sS%<!sSE=3L4!uX%=!sSE>3L7!x]%>!sSE?4L16!t%%?!sTE@4L12!sT%@!sTEA4L18!v\%A!sTEB4L2!ze&B!sTEC4L2!w`&C!sTED4L2!|>&D!sTEE4L2!w5&E!sTEF4L2!xe&F!sTEG3L6!u,%G!{>?2!sS$H2G!v/%Hi5I2G1!s2$I!s^+!#:98!#wd$:i5J3SST!sY$J!t9?!tf%K3SPB!sS$K!sSCp!#==~!#==3!tm%L3SSS!tm$L!sSEM3RTC!sS$M!w&C!#K|N!$wt&2!?I?_2!?I?'!E+I$[p+02!?I?B2!?I?[2!?I?Me!yP'N2A!{7%N!z&?!w3%O2A5!sR$O!sRC!yN20!yN~!yN+P2A!|D%P!sREQ2A!#3%$Q!sR'1!yLg!#qu%2!>`lW!E\n'!>`l'2@p!11S%2!>`l'!E\n:!>`l[2!>`lMSZheQZhei5R3HHIpB215Ri5S3Hfl!s3$Si5T3HKF!s3$Ti5U3HIN!w/$Ui5V4HOU!#4T$V!z'EW5Hstrm!sU$W!x@EX3H!#5'%X!sSEY3HHD!sS$Y!sSEZ3HPV!sS$Z!sSE[2HW!sR$[!sRE\2H!#5>$\!sRE]3Hsp!sS$]!sS?!#9B$^2H!#5j$^i5_4HGR!vd%_i5`2MF!s2$`!}+G4h!sLHi!sLH!#PmC!y%Cp!#Q50!sL?!;RVD5a2Zs!v$$a!sxH!#Qa~!#Qa3!u`%i5b2MP!tr$b!y7Ec2M!yc%c!tRH!#TO~!#TOU!u:%d3Hsc!u;$!#Zx'!#7=:i5e4El!=W{$5ei5f3Eh!s3%f!xjEg3Ew!sS%g!sS=i5h3HS3!sM$hi5i3HRZ!s3$i!t/Ej2H!#4:$!#Z?'1!#VZ:5k3H!#]e$5ki5l4Hfl!sm$5li5m4HD!#GM%mi5n3Hl!v<%ni5o2P!#F4$oi5p2P!sK%pi5q3P1!#=:$qi5r3P!4k:$5ri5s4HTA!td%si5t4HSPL!s4$ti5u3HA!~v%ui5v3HDI!s3$vi5w2!tB&wi5x1!#62$xi5y1Y!s1$!#k@$Yi5z2m!#<k$zi5{4reg!v~%{o").
Qed.

(** * both: f + 0xa88 -> the insert loop's head f + 0xaf8: sym_next / sym_end read (bflush), lookahead -= prev_length
    - 1, prev_length -= 2, max_insert = strstart + lookahead - 3 (a5, addw), strstart + 1 (a2, addw) *)
Definition mC_st (Z0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead Z0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0 + 1 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length Z0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length Z0 - 2).

Definition CPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 168)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128));
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 184)); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)) 3); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3);
   (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 184)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

Lemma mC_blkL : forall regs m1 m Z0,
  DI m1 m Z0 -> AF m -> SPLL m -> MAREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Z0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Z0 < 2 ^ 31 - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0 < 2 ^ 31 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length Z0 <= 258 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length Z0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0 + 1 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Z0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0 < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next Z0 < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end Z0 < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xa88)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xaf8)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (mC_st Z0) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ MAREGSL R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next Z0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end Z0)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Z0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Z0 - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Z0 + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m Z0 HDI HAF HSPL HRG P11 P12 P13 Hst Hlk Hpl Hpl1 Hsl Hsn Hse.
  open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HRG as ((Q28 & Q29 & Q30 & Q1 & Q31 & Q25 & Q9 & Q18 & Q8 & Q2)
                     & Q19 & Q20 & Q21 & Q22 & Q23 & Q26 & Q24 & Q27).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184.
  pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6a_sym_end _ _ _ _ Hsc) as C5904.
  unfold cell in C172, C180, C184, C5900, C5904.
  run_gen_open CPINSL 40%nat [false; false; false; false; false]
    [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 5904)); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
     RVal (EVar 38%nat); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 180)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EVar 39%nat); RVal (EAdd (EVar 32%nat) (ELit 180)); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 35%nat)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 259)]
    [ds_strstart Z0; ds_lookahead Z0; ds_sym_next Z0; ds_sym_end Z0; ds_prev_length Z0].
  (*               (proof only): the open-assert obligations, then run_cfg's post step one sentence per goal,
     only on the 6 of 8 goals it closes (elsewhere it changes nothing) *)
  6: ob_acc.
  5: ob_rg.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  7: dfl_post. 6: dfl_post. 5: dfl_post. 4: dfl_post. 3: dfl_post. 2: dfl_post.
  all: side_only ltac:(try solve [spill_rd | region_sep | bcond_close]).
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KLookahead; KPrevLength]; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; unfold mC_st; st_close idtac|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |];
    split; [unfold DSlA6a_1.MAREGSL, DSlA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
