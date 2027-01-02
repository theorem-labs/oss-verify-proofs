(* PROOF-ONLY EDIT e3 (          ,                 ): LiaFastL step 3 + the one-pass keep_arith of the placed ASan twins'          edition; no statement, Definition or Lemma changed *)
(* COMMENT EDIT cf (          ,                  ): 1 comment pc name(s) of the first edit that the text's own `f + off` does not confirm written as `<11-15 pc>` *)
(* PROOF-ONLY EDIT e1 (          ,                   ): HIS at numerals for lia (hisN), keep_arith before div_mod_to_equations; no statement, Definition or Lemma changed *)
(* RETARGET     (                            ,                          ): R1 x1 R2 x1 : the 11-15 image's decimal literals -> the AU image by name (         / R2 of              's                ; meanings in the rules file) *)
(* COMMENT EDIT (          ,                      ): 1 absolute 11-15 image address(es) inside comments written as the containing Both function / object + offset; code unchanged *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
                   
(*                    (both;           's piece                               section 3): deflate_slow on the BOTH
   image, the literal arm (f + 0x5a4, <11-15 pc>, listing l.109639): _tr_tally_lit of window[strstart - 1] (three
   sym_buf bytes, sym_next += 3; UBSan's pointer-overflow / null checks on the window and sym_buf addresses; every
   field read behind its shadow check) to f + 0x744 (litA), then the literal's dyn_ltree count + 1 (UBSan's
   pointer-overflow check against the complement of &dyn_ltree, SP + 96), s4 := S / 8, and bflush (sym_next ==
   sym_end) ? the flush (f + 0x7a0) : the tail (f + 0xe68) (litB). State DeflSlow6_3_free.slit1. Template
   D6A/DSlA6a_10.v (ASan f + 0x598; its run lists do not apply; the ASan frame slot SP + 248 := S / 8 is the both
   register s4). Kit: Both/D6A/DSlA6a_1 (                   ). *)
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
Ltac2 kr_t_DSlA6a_10 () := KReplay.lz_vm "#%bYC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DSlA6a_1=DSLOW_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w6HREGSL!{425Logic2eq00C8!{+[PropExec4getrK!|`D!}u>1Z!}n/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}>mul!we83and00!s^<2le!vp@1!s`>tC!#4jj6ZIface7arr_ge!s~m!#5j/?ds_dyn_ltree_fc!t4y;ds_sym_nex!u>z:!t0&end!zn_7BitsLib2BR!#39m6Segs6a8s6a_segs!#9QxFd!vyy>ds_lit_bufsize!u3yRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash!t1$!#<s9x00I!~l[4LibA5ExecF7mstepsF!#=igmkst!#3bt7s6a_romC>!}Tn!#@w%03FXG4Walk8litB_pcL!xAy@set!#:+x!#<:-se!#=:s6wrap16!#LG;3nat00!#:7^6MemRel4cell!#@~<sub!sC<6of_nat!#G0v7FL!#G16!uv,4bool!uwa9!#Dx$Tac6reg_inK!t;<list!#Ft3!sF31K!t{A2!#?,f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!{vl9TreeM!s0$!}y$len!t{i9dsl_pendA!|Tf9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#Lw7notK!#Z,B2!vDf5cell!xyi8p!#CX%K!#6m?2!sEA1!#9Rwlen!uZh6p!#E+$!srjhea!z_aZ!#43&z!#43q6p!#EY$!tkg9zsl_inpu!#;'n<DeflBlkApi6a:zsl_outA!#]Ao!#Lu+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_outC!#6N;length!#XOycs_out_!#QB{<cs_avail!#@`c!vN'5zp_in!t|y8cs!~it!yR,5dsh_K!t%x9dsh_flush!#k-x6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!}d&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#CFd!|-'8z!#D<&!#NrmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#JT75proj1!xRr9!tE&ok!xXq6uar_o!#He\3Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#xsA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!|1r7A_SHGOT!s}wVAR!#7[rSHB!#bl;4lxor!#|S?3!wbn7TrApi6a6ubt_S8!#DBxUBT_!$$T<6modulo!#?I_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#O/x8apart_ijI!$-f<0C4!w^&9micromega;ZifyClasses;rew_iff_rev!#;92Peano2lt!siB5mkre!#kb34Znat5Nat2Z6inj_lt!$0\72eq01I!t/5:ZM!t:,!sw$!vT$!$;J=!#iT$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#noA1!sxA=!sx0C!xo<4fi!$/i`:FillWinMem5!}P$!|^,5Lists7ListDef3nth!xk=prod!#s8]!#43'!#]9%_free:zr_!#PV%K!tGA1!#W<x!$6+0dl!t4~yn_d!$7:~!t42!uB{=ds_bl_!u@~!t21!u>{;!t2%coun!$:`y!$2J%p!#_6yds_dept!#]+n4DS6a=ds6a!$=s+!t+r<!t++end!#;Z?2!#;<E8!sJF5!#98H3!#:&D2!$1B~lk8lxor_m1S!tXE!t{F7!#Fw;8eqb_spec!#8:;7reflect!$Gx=3eqbK!#9>96Forall02I!#:T]6!$,5$8sidecond!$0|a!st'c_deno!#jM_!$-w+3mkE!#ms;3app!t5i6NoVa!#}B`!ss,2F!$1li3F0'K!xOo5!st_!$QN,4e!}c$!stp;!stp8!stp3!stp1!xBp1K!$c}?5Instr;branch_!sX$6!uDp9!stp:!uDT2!vlp3!stf6!#H>$01!~di=symex_read_le!$Gtd3rd!$1#_!$]6-ed!$5`C1!$k]:?!s<26BvBase=bytes_le_to_ZK!#OG?!#Uv/2!#?lC5Psatz06!sOK4!#>B=3Pol!#SAE!sp&!tjL5!sOK7!v8N1!#D4?3!#CDH!#VHE4!#DZE6!sJF!#BZE5!$Qt8or00!#qu78eq_ind_r!#BM;9mod_small!#`@n!#g>$Sym6sh0_rd!w|N3C3!#nA$7tactics<f_equal_help!u\86!u\%!#CM_!$?b$<cell!#3z$!$Lnx9sh_apartS!#FbB1!#Ele9scs!#Emn=!tj%_of_rev!#ce73and!#8Qj7pins_okI!#<Yn0!#8Sjvv!u\i8vb_go!#HUk8f!sup7rg!su$I!#>_l!#N-f7flat_ok!#M;<s!~ob!u&&sok!t5@fst!#lw=9is_nonneg!#e]59SatDivModCZ_div!sP&!sWJmod!sW2!#81:>pow_pos!sNC:pow!sJC7div_mo!#uS<=mod!t;$boun!sMBneg!sM25!u^$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Vz;:comparis!zA$!uW<!sL%e!#=FE7!#<{75False00!#D-J>Riscv!sE+8store_ok!}ui>!#Gl$!s{'!u$3!#uG%e!v/5!#t|3e!$+I@;bv_unsigned!#v=A7!#w$%!sMB9and_morph!sOB6eq!su%!#A76!#x8$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#y6Dapp!#~~<to_na!#=Ii8!#7f%!#8]\!$oD,6acc_in!sqg<rng_acc_litZ!#d,~lk3FRf!t0~alk4FRsd!u;~!u;%!#=h_7!y$%F7accs!#3ea!sr'8run_accs!#GPv5dslCA!{ki;entry!%<{$!uog<symexF!#}C%!#?Ld9sym!%>i%1!#\Fo<!#C=fs!v\$!$>d]!sr51I!vSp!#E$f3run!%C,=N00!#;G@5bv_eq!#FYfreg!}Xc!w5+_reg!#J$jchang!$n}`!st-sr_pi!$rQ`!u\&5sr_i!#Icginv!w?i4s_pc!snf9mem!#Tod!vF+_log!#dx[7CatExec6wbytes!#cfRZ_to_le_!sc%!#5;h6szwrap!$>jxDI_st_fcK!$'Jxtree_i!$3Fn!$|@+4toff!s~v5tsiz!#<0\!$Cu78sxaddm16!$0\yset!$2r~!x8'fc!$ZZx9AF_!}#&!}ocD!$mk$_!}@l!#dc%;sub_frang!suhA!su-_later!s{f@!s{/here!$H&9x01!#3Tw7DI_eqs!%+tf@cell_write_other!#lh;tra!#<Og6s!%O}$!#>7g:!%6R$_sub".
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
(* af_fwd_rec, stopping where an AF fact for the memory already exists (the later parts of a cut forward) *)
Local Ltac af_fwd_rec2 HAF M :=
  lazymatch goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M |- _ => idtac
  | _ =>
    lazymatch M with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
        af_fwd_rec2 HAF M1;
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
    end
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

(* both: DREGSL as pins: S = var 32, SP = var 33 *)
Definition LPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 168)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128));
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 184)); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3);
   (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 184)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 176)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 164)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160))].

(* both: vars 35 strstart - 1, 36 c = window[strstart - 1], 37 W, 38 PB, 39 lit_bufsize, 40 sym_next. The reads in
   the code's order: the shadow bytes of &window and strstart, W, strstart, the window byte's shadow, the shadow of
   &sym_buf, c, the shadow of &sym_next, sym_buf (PB + lit_bufsize), sym_next, then one shadow byte per sym_buf byte.
   The field shadows re-checked before each byte, sym_buf and sym_next re-read, are served by the first reads and the
   stores *)
Definition LITARDL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

(* both: the literal arm's 24 branches to f + 0x744: shadow checks (not taken), UBSan's overflow / null checks of
   &window[strstart - 1] and of the three &sym_buf[sym_next] (taken) *)
Definition LITADIRL : list bool :=
  [true; false; true; true; true; false; true; false;
   true; true; true; false; true; false;
   true; true; true; false; true; false;
   true; true; true; false].

(** * both: f + 0x5a4 -> f + 0x744: the tally's three sym_buf bytes *)
Lemma litA_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> DREGSL regs ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X <= 2 * ws ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 <= 3 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize X ->
  (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) j < 256) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x5a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x744)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.slitA X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ HREGSL R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 96) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - 1))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - 1) * 2 ^ 2)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 15; 16; 17; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hs1 Hsn0 Hsn3 Hwb.
  open_m HDI HAF HSPL.
  pose proof HRG as ((Q28 & Q29 & Q30 & Q1 & Q31 & Q25 & Q9 & Q18 & Q8 & Q2)
                     & Q20 & Q26 & Q22 & Q23 & Q24 & Q27 & Q21 & Q15).
  pose proof HDI as (_ & (Cw & _) & _). pose proof HC as (Lw & _). rewrite Lw in Cw.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2. pose proof (amem_bndS _ _ AM5) as B5. pose proof HAF as (_ & _ & SSW & _).
  pose proof (zrh_W _ _ _ _ _ _ _ HL) as ZW. pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as ZPB.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_sym_buf _ _ _ _ Hsc) as C5888. pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900.
  unfold cell in C172, C96, C5888, C5900.
  pose proof (Hwb (ds_strstart X - 1) ltac:(lia)) as Hw1.
  assert (Ecc : wrap8 (arr_get (ds_window X) (ds_strstart X - 1)) = arr_get (ds_window X) (ds_strstart X - 1))
    by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  run_gen_open LPINSL 140%nat LITADIRL LITARDL
    [(35%nat, 65536); (36%nat, 256); (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 18)]
    [ds_strstart X - 1; arr_get (ds_window X) (ds_strstart X - 1); W; PB; ds_lit_bufsize X; ds_sym_next X].
  (*               (proof only): the open-assert obligations, then run_cfg's post step one sentence per goal,
     only on the 21 of 23 goals it closes (elsewhere it changes nothing) *)
  6: acc_open.
  24-32: try symexF_acc.
  15-23: try symexF_acc.
  6-14: try symexF_acc.
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
  17-19: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
  13-16: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
  9-12: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
  5-8: (unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto).
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: sc_open.
  45-47: symex_auto.
  34-44: symex_auto.
  23-33: symex_auto.
  12-22: symex_auto.
  1-11: symex_auto.
  22: dfl_post. 21: dfl_post. 20: dfl_post. 19: dfl_post. 18: dfl_post. 17: dfl_post. 16: dfl_post. 15: dfl_post.
  14: dfl_post. 13: dfl_post. 12: dfl_post. 11: dfl_post. 10: dfl_post. 9: dfl_post. 7: dfl_post. 6: dfl_post. 5: dfl_post.
  4: dfl_post. 3: dfl_post. 2: dfl_post. 1: dfl_post.
  all: try solve [spill_rd | region_sep | bcond_close].
  apartF 0%nat 5%nat A05.
  (* the run's end, its steps as sentences in the same order (the run's facts matched by the same patterns) *)
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M
      [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0; KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) 0;
       KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 2) (arr_get (ds_window X) (ds_strstart X - 1))]
  end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?Mi _ _) _ _) _ _) _ _ =>
      af_fwd_rec HAF Mi end end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    lazymatch M with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?Mi _ _) _ _ =>
      af_fwd_rec2 HAF Mi end end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => af_fwd_rec2 HAF M end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => exists R, M; split; [exact Hms|] end.
  split; [eq_DI; unfold slitA; st_close ltac:(first [rewrite Ecc | rewrite Z.mod_small by lia]) |].
  split; [the_AF|].
  split.
  { intros a0 w0 v0 Hc Ha1 Ha2.
    do 3 (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
    repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
    exact Hc. }
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split;
    [unfold DSlA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
    repeat (split; [reg1 HR Hfr|]);
    fr_weak Hfr
  end.
Qed.

Definition litB_pcL (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next Y =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end Y then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x7a0)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xe68)) : word).

(* both: litB's entry registers as pins: HREGSL, s3 = strstart's shadow byte address, a1 = &window's, a2 =
   &sym_next's, a3 = c (var 35), a4 = 4 c (litA overwrites a5, so DREGSL does not hold here) *)
Definition LBPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900));
   (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5888)); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 168)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128));
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 184)); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) 2)].

(* the literal's count read: a stride-4 tree entry, by its cell fact (the hook reads strides 1 and 2 only) *)
Local Ltac fq_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* both: the read of a complement cell (SP + 96 / SP + 40): its value is the 64-bit pattern *)
Local Ltac cmp_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H | reflexivity]
      end
  end.

Lemma lxor_m1S : forall x, 0 <= x < 2 ^ 63 -> (Z.lxor x (-1)) mod 2 ^ 64 = 2 ^ 64 - x - 1.
Proof using.
  intros x Hx.
  assert (E : Z.lxor x (-1) = - x - 1) by (rewrite Z.lxor_m1_r, Z.lnot_eq_pred_opp; lia).
  rewrite E. rewrite <- (Z.mod_add (- x - 1) 1 (2 ^ 64)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** * both: f + 0x744: dyn_ltree[c].Freq++, s4 := S / 8, bflush (sym_next == sym_end) ? the flush (f + 0x7a0) : the
    tail (f + 0xe68). No frame store (ASan's SP + 248 := S / 8 is the register s4 here) *)
Lemma litB_blkL : forall regs m1 m Y c,
  DI m1 m Y -> AF m -> SPLL m -> HREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5900) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (c * 2 ^ 2) ->
  0 <= c < 256 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c < 65536 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next Y < 2 ^ 18 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end Y < 2 ^ 18 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x744)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (litB_pcL Y) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_dyn_ltree_fc Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc Y) c + 1))))
    /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FLREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 12; 13; 14; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_10 ()) [] "#;p_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dg0062S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007JS1Fg008lS1Gf3f2f1O<g00:KS1H!s]:Q1FQ1Gf3O8g00;fS1I!sO%5flush!sI$f4O4g00=?S1J!sC%2spf7O3g00>ZS1K!uX%?4S1Lf8g00@;S1MQ!vb$@^S1NQ11!s%$!vL$OO1S1PO1S1Qg00A<S1Rg00AXS1SQ15Q1QO2dO3O2g00B;S1Tg00CES1Ug00CbS1VQ1Up,1SQ1N!wR'!t'%2Q!x$%WO1S1XO1!s$%S1YO2S1Zg00D?S1[!s]'!x-&\Q!tl&!s6&]O2S1^O2S1_!t/-!s%J1!s%O!t?&`O1S1aO1S1bO1S1c!u-'!s$/S1d!s=7!sE,e!s,%fO2O1S1gO3Q!wZ$Q1Lf9Q!wP$!u]'!v@$hO1S1iQ1RQ!w9&i!w9&Q1TQ1UQ!w&7!u[/!u1&jO1S1kO1S1lO1S1mO1S1nO1S1oO2S1pQ!vf%qQ!tf'r!tf/:!tf-!sj$s!t^-s!t^E!xb+!tg/!uO$tO1S1u!tq%vO1S1w!vI/xO2S1y!tj&z!tj$S1{O1S1|!tm/;!vU1!ua$}O1S1~!tu-~!tu,f7O1!sf/<!sf-2Q!xT$20O1S21!sf,21!sf,g00D\S22f8Q1[Q1\Q1\O2S23O2S24O1!|y$E9S25g00ETS26g00F0S27f9O2S28g00FNS29f9!vB-;O1S2:O1S2!s0$<O2O2Q25Q26Q27g00FjS2=Q1Dg00HBS2>f;O1f:O3S2?O2Q29Q2?!{k?!s|%@!vv$2A!s,%B!s,%CO1S2DO1S2E!tC3IhS2Ff<O1!t1&!s2$!uk'!t;%OO1S2GO1S2HO2S2I!si3KJS2Jf=!si+!s2$Q!sN%f<Q!#6+G!#5M%@f?f>O<Q!vw$LkS2Kg00N2S2L!up:1!s/-!s%5kO1S2M!}U22NO!}j52O!vy=1Q2NO1S2P!s\5Q!te<!sT7Rg00OMS2S!u{=O6S2T!vH1Q22g00PeS2U!sQ$O1!tC$7O1S2VO2S2Wf@f?O;!vS%RJS2X!w7MAf@g00SbS2Yf?O1g00UBS2Z!s2&V`S2[!s2&X>S2\f?O1O?Q25!|i$Dg00Y\S2]f?O1Q2]!tm&O3!sG/[<S2^!sG%^!sG,!sD$Q2U!s?%!uO'O3O2O2O2g00\_S2_Q1>Q1>Q2_Q1BQ1B!uX%]9S2`Q2Lp,3RNGg00^GS2ap,2fxfE!~F$<!#4G0!yF5!s+21Q1PO1S2bO1S2!#8A/S2!#893S2eQ1RO3S2ffCg00_NS2gO5Q!tQ'1g00`hS2hfBO1f0Q2gO5O4!v0$!{oNDf0g00bOS2ifBg00d6S2j!vQ$>!s~$Ag00eNS2kQ1UQ2=!s@/O3!uu$3O1O2O1O4O2!|_$Q!#?YB0O8S2l!sP$Dg00feS2m!s1%gDS2nQ2LfFf2f1f0O5Q26g00hLS2o!si&NQ1wO1S2pO2S2qf3O2S2rQ26Q1Uf4g00hiS2sf!tc$!sX$O2S2tQ!s}%6f5f4f3O5!#BY$!#B_%2u!s/%i201vpB1120i211w!s1$1i221a!s1$2!y,%iIS2v!#AE+1O3S2wQ16Q15O1S2xQ1Kg00jeS2yg00kES2z!w&$lRS2{Q2x!#8p,WO1!xQ$Q!s?0s!xe&|!s=1~!s=&}!s=02!sh%S2~Q!t+32!t/$S30!t4&S31g00m2S32Q2x!{k$!s$&S3!#BV$mRS34O3S35!#:p+3f1O2S36Q1LfG!s2%7O3!vP'31r!v:$!|^&O2O2i241MpB0124O2i251R!s3$5O2f0Q2KQ2LQ2OQ2QQ2RQ!#414WfBfAO;Q25Q!#3eNDfCQ2YfBO1Q2Z!s,%[!s,%\fB!#3Q/Q2]!s?%!#3L5Q2^!sB%!#3G6B!#3G6!tvSEfDQ2YfC!tv%!s,$[!s,%\fC!tv4C!tv>C!tv;C!tv5Q!#586Q!#53,!#3['IQ2ffGQ!#3o0Q2hfF!#3j]Hf0Q2ifFQ!#3`'FO1fEQ!#3[1!s;$!#3[:!#37&Q2m!s+$!~-$J!#3,+u!~1+12!s+%1!}k+Q2wQ2xQ!{<+!{3%Kf1O2!{0'!{'3!z~'!zy/!xUNGfFQ2YfE!xU%!s,$[!s,%\fE!xU4F!xU>F!xU;F!xU7!s{-G!s{>G!s{;G!s{3!yPMMQ2ffK!yP6J!yP^L!yP%J!yP,JO1fI!yP3!s;$!yPPN!yP_O!yPR!wZ+I!wZ>J!wZ;J!wZ5!s]-K!s];K!s]1!x7MQQ2ffO!x76N!x7^P!x7%N!x7,NO1fM!x73!s;$!x7PR!x7_S!x7Y^fM!w<;N!w<1g00n2S38!#;;CPfOf=!#KV&o=S39!sY/fP!sR'fOO8!sK$10NS3:Q2L!sB%fO!wZ$g011^S3;fOO1!s5%3;S3<!sM'p!sM,4JS3=!tY+fP!zL$g015WS3>!sz%g016aS3?!zg%3>fPg017oS3@p,1pO1Q2WO3Q1=g019BS3A!u|$A!sw&0O1g019[S3BQ1@O1S3CO3O1S3DQ!sP'fRf1O1Q!s?%!#?7&61x!wO$6!wO,!#51&!v22Q!v2+P!v2$Q!v,%!s=$fP!za%3;fP!v$$Q!u{%Q!sV&!sC%!uv-Q!u[+!sf$Q!ul-QQ!ug3Q!u;/S!u;4!u65!}3MVQ2ffT!}36S!}3^U!}3%S!}3,SO1fR!}33!s;$!}3PW!}3_X!}3R!xm2S!xm+R!xm/T!xm$S!xm+S!xm/T!sV$S!xm5T!x\+T!xm3T!xmAV!xmH!tl'U!tl$T!tl+T!tl/U!tl$T!tl5U!t[+U!tl3U!tlAW!tlD!zYMZQ2ffX!zY6W!zY^Y!zY%W!zY,WO1fV!zY3!s;$!zYP[!zY_\!zYS!xK$W!xK$V!xK+W!xK/X!xK$W!xK5X!x:+X!xK3X!xKAZ!xKF!tW$X!tW/Y!tW$X!tW5Y!tF+Y!tW3Y!tWA[!tWB!yzM^Q2ff\!yz6[!yz^]!yz%[!yz,[O1fZ!yz3!s;$!yzP_!yz_`!yzS;fZ!x6/\!x6$[!x65\!w}+\!x63\!x6A^!x6D!tK']!tK$\!tK5]!t:+]!tK3]!tKA_!tK@!yYMbQ2ff`!yY6_!yY^a!yY%_!yY,_O1f^!yY3!s;$!yYPc!yY_d!yYS!x&$_!x&$^!x&5`!wq+`!x&3`!x&Ab!x&B!t61a!s}+a!t63a!t6Ac!t6>!y8MfQ2ffd!y86c!y8^e!y8%c!y8,cO1fb!y83!s;$!y8Pg!y8_h!y8S!wm-c!w\+d!wm3d!wmAf!wm@!sh$e!sy3e!syAg!sy<!xfMjQ2ffh!xf6g!xf^i!xf%g!xf,gO1ff!xf3!s;$!xfPk!xf_l!xfS>fg!wX3h!wXAj!wX>!sf$i!sfAk!sf:!x>MnQ2ffl!x>6k!x>^m!x>%k!x>,kO1fj!x>3!s;$!x>Po!x>_p!x>Uk!wEAn!wE:fV!#coOnfmQ2YflO1Q2Z!s,%[!s,%\fl!#co%g01:=S3EQ2Lfng01;FS3F!ti&!v^&g01<TS3Gg01=3S3H!s8$=RS3I!v_$Yfm!#~3$=!s5/O7!z$$!s~+>jS3J!s~'\Q3G!s%$HO1O1S3KQ!sr&Z!sr1Z!sr9@6S3L!sr-!se+[!se1[!se-g01ABS3M!sj'BSS3N!sj%!v[&1SQ2\!sX$6!sV%C_S3O!sV$!sH$!sD'4!sD%DnS3P!sA23!sA%FQS3Q!wmMofn!sg'<g01GmS3R!sK$!vk&!u~&!uF&!sQ'5!yz,!#6fNsQ2ffq!}N6p!}N^r!}N%p!}N,pO1fo!}N3!s;$!}NPt!}N_u!}NS!yw$pQ!{f3!zh'!y|'Yfo!{W1o!zc3qQ!{R0!{E-p!{E1p!s`6!{@:!s`0[!s`0M!s`&!{67p!{6&Q!{1%q!zn+p!{1&Q3P!s<2!#9Z$!{#Nrfq!sb'<Q!zz-p!zz%!s,$!u$$!sL'!zz2!us'r!vU<q!vU1q!vU3r!vU<!s`0[!s`0M!s`&!vU7q!vU1r!v?+q!vU-!s<1!vUTsfr!sb'!vU0q!vU%!s,$!u$$!sL'5!~OWwQ2ffu!~O6t!~O^v!~O%t!~O,tO1fs!~O3!s;$!~OPx!~O_y!~OXt!z4<s!z41s!z43u!z4<t!z41t!z43u!z49t!z41u!yv+t!z4-!s<1!z4Tvfu!sb'!z40t!z4%!s,$!u$$!sL'5!}a7v!uq<u!uq1u!uq3v!uq9u!uq1v!u[+u!uq-!s<1!uqTwfv!sb'!uq0u!uq%!s,$!u$$!sL'5!|}U{Q2ffy!|}6x!|}^z!|}%x!|},xO1fw!|}3!s;$!|}P|!|}_}!|}Xx!yP<w!yP1w!yP3y!yP9x!yP1y!y:+x!yP-!s<1!yPTzfy!sb'!yP0x!yP%!s,$[!s,%!sL%5!|A0!u5$z!u59y!u51z!tw+y!u5-!s<1!u5T{fz!sb'!u50y!u5%!s,$[!s,%!sL%5!{]Rp+01@Q2ff}!{`6|!{`^~!{`%|!{`,|O1f{!{`3!s;$!{`Op+01A!{c^p+01B!{fS!xu$|!xu9{!xu1}!x_+|!xu-!s<1!xuT~f}!sb'!xu0|!xu%!s,$[!s,%!sL%5!{&-!te$~!tO+}!te-!s<1!teS!yR$f~!se'!th0}!th%!s,$[!s,%!sL%5!z]TDQ2f!w|$!z`5!x{$!zc]p+01C!zf$!so$!zi+!s}&!|&&!zo0!sA/!zuSE!zubF!zuSO!|>'!xU'!u,%!xn+!vt$!sB/A!xtZC!wf&!sk+!xz/!s:&Q2Z!s0+[!s0+!sX+5!zn+!te$C!te/B!teZD!sp$!sk-!te3B!te+B!te+B!te+B!te%!zkPH!zk&F!zk9E!zkaG!zk+E!zk0E!zP%D!zk6!sA'!zkSI!zkbJ!zkS!xe$E!xe/D!xeZG!wG&\!uv&!xe4E!xe+E!xe+E!xe+E!xe'!tGTH!tL$!sm&F!tG6F!tG+F!tG+F!tG+FO1O5!z+PL!z+&J!z+9I!z+aK!z++I!z+0I!yi%H!z+6!sA'!z+SM!z+bN!z+S!xGQJ!u{&!wm$H!xG$25g01IFS3S!sG$O1Q25!sz&!s6+Q3=g01JdS3T!t1@!t#&IO1O8!w?$!si%!#mI%!s3$Q!$Y`'FO2S3UQ1F!#hL3p+01L!#y&@!zM1J!zM+J!zM+J!zM+J!zMTP!zM&N!zM9M!zMaO!zM+M!zM0M!z2%L!zM6!sA'!zMSQ!zMbR!zMO!sL%f0Q!ya%L!ya2M!ya'Q!y\IL!y\'N!sd%!y\-MQ!yO=O!$#SB!t`,N!t`RM!t`'O!sd%!t`-N!t`>P!#{6>!{/1N!{/+N!{/+N!{/+N!{/TT!{/&R!{/9Q!{/aS!{/+Q!{/0Q!zl%P!{/6!sA'!{/SU!{/bV!{/W!y@,P!y@RP!y@'R!uk%!y@-Q!y@>S!$%PB!tNKQ!tN'!}@$R!tN/R!tN>T!#}K<!zf1R!zf+R!zf+R!zf+R!zfTX!zf&V!zf9U!zfaW!zf+U!zf0U!zK%T!zf6!sA'!zfSY!zfbZ!#6oX!y-KS!y-'U!uT'!y-+U!y->W!$'SA!x%%!sf=X!$'S:!yl1V!yl+V!yl+V!yl+V!ylT\!yl&Z!yl9Y!yla[!yl+Y!yl0Y!yQ%X!yl6!sA'!ylS]!ylb^!ylY!u&$X!xF>[!xFIY!xF+Y!xF+Y!xF+YO1O5g01L=!wEC!%8J'ra!wR/,2HH!v^&5Q26Q1F!sD$O2Q26!sN&!%+5'cO1S3VO2S3WO2S3XO2S3Y!sa,27p,1SO2S3Z!$xB$p,!%3u5!$|_'!%2,$3[!$|F/3\O2S3]Q!t0%^O2S3_!t0'9Q27!#}t'!to$Q1U!#~,+22Q1\!$fA,2S3`O2!sp$O2S3a!tw/!#s:'!sm,!#sK&!s[0b!s[1L!s[3L!tJ1^!tJ-c!sm-d!sm1@!sm3!$2k,!s[,e!s[1N!s[3!s7&!w#020O1S3fO1S3gO1S3hO1S3i!s{-j!s{/g01M_S3k!y=$!t%/!s8'!}9$sg01NkS3lQ1Dg01OKQ2\!u^'!u`$mO1S3ng01Pl!sA/S3oO2S3pO2S3q!tO+r!tL/ROS3s!tL-9!tL$!s8'!#mq$g01SZ!tA3tO2S3u!s{+vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}!#6m%YQ3}!#5^Oa!#5^%_!#5^8^!#5^``!#5^'^!#5^/^!#5C$]!#5^5!sA'!#5^Rb!#5^ac!#SdR!w1%5Q3_Q3|!w:Pe!w:&c!w:9b!w:ad!w:+b!w:0b!vw%a!w:6!sA'!w:Sf!w:bg!w:S!w1%5Q3aQ3{!w:Pi!w:&g!w:9f!w:ah!w:+f!w:0f!vw%e!w:6!sA'!w:Sj!w:bk!w:S!w1%5Q3bQ3z!w:Pm!w:&k!w:9j!w:al!w:+j!w:0j!vw%i!w:6!sA'!w:Sn!w:bo!w:S!w1%5Q3dQ3y!w:O21!w:&o!w:9n!w:`20!w:+n!w:0n!vw%m!w:6!sA'!w:R22!w:a23!w:S!w1%5Q3eQ3x!w:P5!w:%23!w:822!w:a4!w:'22!w:/22!vw$21!w:5!sA+!w:S6!w:b7!w:S!w1%5Q3jQ3w!w:P9!w:&7!w:96!w:a8!w:+6!w:06!vw%5!w:6!sA'!w:S:!w:b;!w:S!w1%5Q3rQ3v!w:P=!w:&;!w:9:!w:a<!w:+:!w:0:!vw%9!w:6!sA'!w:S>!w:b?!w:SrQ3vg01U9p!#Q}c6Q27Q1G!#L<%GQ1FO2O2g01VT!t'i!sN'O2S3~Q26!s6'!w%$4O1S40O2S41!tC$X3!tC]A!tC'g01YPS42Q3U!#TG71Q1tO1S43O1S44O2S45O2S46!tP$Zj!tPUUQ2!s+$1NQ2:O1S47!#Tv3!s%-2GO1O1S48O1S49!#T~/4:O2O2S4;Q2p!uI&S4<!#v6$\MS4=!#u%'4;O2S4>!s-&?Q25Q4=p!%4Y$]eS4@O2S4A!s=%!#UK+3`O2S4B!s='!#Ts-S4C!s='!#TU&3cO2S4D!s='!#S}-S4E!s='!#S_%g01^oS4FO2S4G!s?$!#Ru'3pO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4O!sz$?Q4N!#3NOE!#3N%C!#3N8!%UjX!wJ%+02D!#3N'B!#3N/B!#33$A!#3N5!sA'!#3N:!%Um<!tD$f0O8S4P!#3r8F!#3raG!#3rQ!wU&5Q4AQ4M!w^PI!w^&G!w^9F!w^aH!w^+F!w^0F!wC%E!w^6!sA'!w^;!w:;J!w:b!%MvR!w1&5Q4BQ4L!w:PM!w:&K!w:9J!w:aL!w:+J!w:0J!vw%I!w:6!sA'!w:SN!w:b!%K`R!w1&5Q4CQ4K!w:PQ!w:&O!w:9N!w:aP!w:+N!w:0N!vw%M!w:6!sA'!w:SR!w:b!%JcR!w1&5Q4DQ4J!w:PU!w:&S!w:9R!w:aT!w:+R!w:0R!vw%Q!w:6!sA'!w:SV!w:bW!w:S!w1%5Q4EQ4I!w:PY!w:&W!w:9V!w:aX!w:+V!w:0V!vw%U!w:6!sA'!w:SZ!w:b[!w:S!w1%5Q4GQ4H!w:P]!w:&[!w:9Z!w:a\!w:+Z!w:0Z!vw%Y!w:6!sA'!w:S^!w:b_!w:SGQ4Hp+02X!#BMB!v#$!%VJ&`=S4Q!w?$O!%V5%a[S4R!u;&!%=`$4@!w3%!s=,!#H0/!sB4J!sB>!#H:,!sB4!#H?,!sB4!#t}&4F!xg&D!w4$6!#HE+f1O2S4S!#tS$f2!s5%TQ3qO2S4U!#xn$f2O2S4Vg01boS4W!t,&bf4f3O4!w1%S4X!w:+000i274len'!wH$7i282P!s2%!v^&dBS4Y!tu+2qQ2o!w+%O2S4Z!tz$g01eYS4[!w+,!u4-s!u40\Q26Q4TQ3uO2S4]Q!tZ1!tR%!tL/g<S4^!wX53!v\$^!vu5!s?1!#Kw-3!#|/&tO2S4_!sK&^!#vm-t!zL'!zF,!s$3!~IPb!~I&`!~I9_!~Iaa!~I+_!~I0_!~-%^!~I6!sA'!~ISc!~Ib!%CSR!}g%_!ya%!|3+`!}b9`!}b>`!}b>`!}b>`!}b>`!}b;4SQ4UQ4VQ!}-+e!}-1`!{R>Q!|s+`Q2qQ!|h&Q!|c%`!|c/4\Q4]Q!ssB^!v853!s?0!|B9`!|B3!|7+a!|7T!vQ-a!x$9a!x$>a!x$>a!x$>a!x$>a!x$Mf!x$1a!x$Ha!x$5a!x$6a!x$Ea!x$;a!x$;a!x$<b!x$P!#57Of!#57%d!#578c!#57`e!#57'c!#57/c!#4t$b!#575!sA'!#57Rg!#57a!%KRR!zQ+c!|$9d!|$>d!|$>d!|$>d!|$>d!|$Mi!|$1b!|$Hd!|$5d!|$6b!|$Ed!|$;d!|$;d!|$<e!|$R!vO-e!wg>e!wg>e!wg>e!wg>e!wgMj!wg1c!wgHe!wg5e!wg6c!wgEe!wg;e!wg;e!wg<f!wgN!#4gOj!#4g%h!#4g8g!#4g`i!#4g'g!#4g/g!#4L$f!#4g5!sA'!#4gRk!#4gal!#4gZg!{g>h!{g>h!{g>h!{g>h!{gMm!{g1d!{gHh!{g5h!{g6d!{gEh!{g;h!{g;h!{g<i!{gP!vM-i!wI>i!wI>i!wI>i!wIMn!wI1e!wIHi!wI5i!wI6e!wIEi!wI;i!wI;i!wI<j!wIL!#40On!#40%l!#408k!#40`m!#40'k!#40/k!#3m$j!#405!sA'!#40Ro!#40`30!#40Zk!{I>l!{I>l!{I>l!{IL31!{I1f!{IHl!{I5l!{I6f!{IEl!{I;l!{I;l!{I<m!{IN!vK-m!w'>m!w'>m!w'M2!w'1g!w'Hm!w'5m!w'6g!w'Em!w';m!w';m!w'<n!w'J!#3LN32!#3L$30!#3L8o!#3L_31!#3L'o!#3L/o!#31$n!#3L5!sA'!#3LQ33!#3La4!#3LZo!{'=30!{'=30!{'M5!{'1h!{'G30!{'430!{'6h!{'D30!{':!uU2!s?1!{'931!{'L!vI-1!ve>1!veM6!ve1i!veH1!ve51!ve6i!veE1!ve;1!ve;1!ve<2!veH!~hP6!~h&4!~h833!~ha5!~h'33!~h/33!~M$32!~h5!sA+!~hS7!~hb8!~hZ33!ze>4!zeM9!ze1j!zeH4!ze54!ze6j!zeE4!ze;4!ze;4!ze<5!zeJ!vG-5!vGM:!vG1k!vGH5!vG55!vG6k!vGE5!vG;5!vG;5!vG<6!vGF!~+P:!~+&8!~+97!~+a9!~++7!~+07!}i%6!~+6!sA'!~+S;!~+b<!~+[7!zGM=!zG1l!zGH8!zG58!zG6l!zGE8!zG;8!zG;8!zG<9!zGFg01h!#4['g01j8g01jS!s8'!~/$g01kl!s83mA!s\-nLQ2{g01oiS4mg0213g022=Q1<g022cO2O1Q32Q4mO1O3!vD$g0247!sw%1g025W!s2&!td%fIO3!uZ%!yR+9g0276S4n!&$}&!s%/KO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tg028MS4uO!sv/Q4uQ!sA$9dS4v!%J}&!sF+:Q4nQ4tQ!s\1:!s\%Q4vO!%+/O3?!}z&=!}z9<!}za>!}z+<!}z0<!}_%;!}z6!sA'!}zS@!}zbA!}zR!tG+<!wW8=!wW-!xE%!'<M5!vA$!vw%!s_+?!v/$q!us$;O1S4wO2S4xQ4t!$W8'5!sW82<O2S4yQ4t!%&s,4!zy$S4z!s[:1!$UF-b!$U%'2S4{!so1!%'^+1Q18O1S4|O1S4}!sW,~!t1G2Q1aO1S50O1S51O1S52!sf&53!t?152O1S54O2S55!t$@3h!sh'6!sh-3iO2S57!tbG1!%&/$58!uu-59!uu82!'9`$5:O!u2$;O1S5<O2S5=!t7>vO1S5>O2S5?!s{:3!tN$@O1S5A!tO'B!sx:47O2S5C!sp45;!tb%DO2S5E!unGXO1S5F!$Za%5GO2S5H!xc:30!sK%I!tl'J!t/=48!sI%K!sr5n!se'L!tn>m!sI%M!x}2AO1S5NO2S5O!sc>9O1S5PO2S5Q!w2:!'7K+S5RO2S5S!su=3g!tZ%T!x{;P!yI/U!tf>l!sI%V!so$!'G<'!s%M!'D5?!s$%S5W!tO:!u^%X!xJ:!{3%!s$$2S5Y!u;>8O1S5ZO2S5[!u>,!'>>%5\!#4E:!zn$]!sW'`O1S5^!#31I}O1S5_!t-%`!tp'a!u>%Q1VQ5Y!'CU$5b!'CU$5c!ux;!}[$d!ux;_O1S5e!ve'!sp$g!tq;oO2S5h!#=8$;7S5iQ5gg02;US5j!#:M%S5k!uW>:O1S5lO2S5m!ym;!'9@&2!#78'S5n!wj,o!t+=5@!sI%pQ4tQ5iQ5oQ!te-q!v=;!|f$r!t];!t`%v!tV%s!ta,tO2S5u!sz;DO2S5vQ4tp,1!|r;!#8-$w!tG$p!sJ:!#7p$x!sJ$y!yOF4|O1S5y!vM,z!uN-!#5=${O!v\:!z\$|O2S5}!v'>!'Ju-5~O2S60!&:L0!s$K!#C0O!%u2%3!%u283A!#C0`!%u2'3!%u2/3!%to$3!%u25!sA+!#C0R!%u2a3F!#C0ZAQ!#A~>BQ!#As$!#Ab3BQ!#AC$!#@p3BQ!#@C$!#@/3BQ!#?r$!#?f3BQ!#??$!#>n3BQ!#>[$!#>53BQ!#>&$!#=i3BQ!#=D$!#<y3BQ!#<i$!#<S3BQ!#<C$!#</3BQ!#;t$!#;Q3BQ!#;A$!#:y3BQ!#:i$!#9i3BQ!#9^$!#9>3BQ!#9'$!#8v3BQ!#8k$!#8c3BQ!#89$!#7{3BQ!#7p$!#7J3BQ5h!s?$k!s?5m!s?$o!s?5!#6$$q!s?5r!s?$u!s?5!#5&9BQ!#4w9BQ!#4l9BQ!#4J$!#4>0BQ!#4'$!#3[\!ss-C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;<C!{;;C!{;;C!{;8C!{;`!#;nO!&&5%3!&&583E!#;n`!&&5'3!&&5/3!&%r$3!&&55!sA+!#;nR!&&5a3J!#;nZE!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;:F!#3;;F!#3;:F!#3;:F!#3;7F!#3;a!sq-G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx<G!zx;G!zx;G!zx8G!zx^!#;3O!&7<%3!&7<83I!#;3`!&7<'3!&7</3!&6y$3!&7<5!sA+!#;3R!&7<a3N!#;3ZI!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x;J!~x<J!~x;J!~x;J!~x8J!~x`!so-K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]<K!z];K!z];K!z]8K!z]\!#:UO!&CD%3!&CD83M!#:U`!&CD'3!&CD/3!&C%$3!&CD5!sA+!#:UR!&CDa3R!#:UZM!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~];N!~]<N!~];N!~];N!~]8N!~]^!sm-O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB<O!zB;O!zB;O!zB8O!zBZ!#9wO!&N4%3!&N483Q!#9w`!&N4'3!&N4/3!&Mq$3!&N45!sA+!#9wR!&N4a3V!#9wZQ!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B;R!~B<R!~B;R!~B;R!~B8R!~B\!sk-S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#<S!z#;S!z#;S!z#8S!z#X!#9AO!&Xg%3!&Xg83U!#9A`!&Xg'3!&Xg/3!&XL$3!&Xg5!sA+!#9AR!&Xga3Z!#9AZU!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#;V!~#<V!~#;V!~#;V!~#8V!~#Z!si-W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd<W!yd;W!yd;W!yd8W!ydV!#8cO!&c^%3!&c^83Y!#8c`!&c^'3!&c^/3!&cC$3!&c^5!sA+!#8cR!&c^a3^!#8cZY!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d;Z!}d<Z!}d;Z!}d;Z!}d8Z!}dX!sg-[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI<[!yI;[!yI;[!yI8[!yIT!#8,O`!#8,%^!#8,8]!#8,`_!#8,']!#8,/]!#7j$\!#8,5!sA'!#8,Ra!#8,ab!#8,Z]!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I;^!}I<^!}I;^!}I;^!}I8^!}IV!se-_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-<_!y-;_!y-;_!y-8_!y-R!#7OOd!#7O%b!#7O8a!#7O`c!#7O'a!#7O/a!#74$`!#7O5!sA'!#7ORe!#7Oaf!#7OZa!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-;b!}-<b!}-;b!}-;b!}-8b!}-T!sc-c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk<c!xk;c!xk;c!xk8c!xkP!#6qOh!#6q%f!#6q8e!#6q`g!#6q'e!#6q/e!#6V$d!#6q5!sA'!#6qRi!#6qaj!#6qZe!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k;f!|k<f!|k;f!|k;f!|k8f!|kR!sa-g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP<g!xP;g!xP;g!xP8g!xPN!#6;Ol!#6;%j!#6;8i!#6;`k!#6;'i!#6;/i!#5x$h!#6;5!sA'!#6;Rm!#6;an!#6;Zi!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P;j!|P<j!|P;j!|P;j!|P8j!|PP!s_-k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5<k!x5;k!x5;k!x58k!x5L!#5]N40!#5]%n!#5]8m!#5]`o!#5]'m!#5]/m!#5B$l!#5]5!sA'!#5]Q41!#5]`42!#5]Zm!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5;n!|5<n!|5;n!|5;n!|58n!|5N!s]-o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr<o!wr;o!wr;o!wr8o!wrJ!#5#O4!#5#$42!#5#741!#5#_43!#5#&41!#5#-41O1!#6L%!#5#2!sA+!#5#R5!#5#a6!#5#Y41!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r:42!{r;42!{r:42!{r:42!{r742!{rL!s[-3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW<3!wW;3!wW;3!wW83!wWH!#4IO8!#4I%6!#4I85!#4I`7!#4I'5!#4I/5!#4-$4!#4I5!sA'!#4IR9!#4Ia:!#4IZ5!{W;6!{W;6!{W;6!{W;6!{W;6!{W;6!{W;6!{W;6!{W;6!{W;6!{W<6!{W;6!{W;6!{W86!{WJ!sY-7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<<7!w<;7!w<;7!w<87!w<F!#3kO<!#3k%:!#3k89!#3k`;!#3k'9!#3k/9!#3P$8!#3k5!sA'!#3kR=!#3ka>!#3kZ9!{<;:!{<;:!{<;:!{<;:!{<;:!{<;:!{<;:!{<;:!{<;:!{<<:!{<;:!{<;:!{<8:!{<H!sW-;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy<;!vy;;!vy;;!vy8;!vyD!#35O@!#35%>!#358=!#35`?!#35'=!#35/=!~r%<!#355!sA'!#35R!+l,a4B!#35Z=!zy;>!zy;>!zy;>!zy;>!zy;>!zy;>!zy;>!zy;>!zy<>!zy;>!zy;>!zy8>!zyF!sU-?!v^;?!v^;?!v^;?!v^;?!v^;?!v^;?!v^;?!v^<?!v^;?!v^;?!v^8?!v^B!~WP!%y[%4!%y[84!%y[`4!%y['4!%y[/4!%y@$4!%y[5!sA+!~WS!%y[a4!%y[Z4A!z^;!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~;4!%t~:4!%t~:4!%t~74!%t~B!si0!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-;4!%p-:4!%p-:4!%p-74!%p-@!}yP!%of%4!%of84!%of`4!%of'4!%of/4!%oK$4!%of5!sA+!}yS!%ofa4!%ofZ4E!zC;!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6;4!%k6:4!%k6:4!%k674!%k6@!sg0!%f>:4!%f>:4!%f>:4!%f>:4!%f>:4!%f>;4!%f>:4!%f>:4!%f>74!%f>>!}CP!%ev%4!%ev84!%ev`4!%ev'4!%ev/4!%e[$4!%ev5!sA+!}CS!%eva4!%evZ4I!z$;!%aF:4!%aF:4!%aF:4!%aF:4!%aF;4!%aF:4!%aF:4!%aF74!%aF>!se0!%\N:4!%\N:4!%\N:4!%\N:4!%\N;4!%\N:4!%\N:4!%\N74!%\N<!|eP!%\-%4!%\-84!%\-`4!%\-'4!%\-/4!%[k$4!%\-5!sA+!|eS!%\-a4!%\-Z4M!ye;!%WV:4!%WV:4!%WV:4!%WV;4!%WV:4!%WV:4!%WV74!%WV<!sc0!%R^:4!%R^:4!%R^:4!%R^;4!%R^:4!%R^:4!%R^74!%R^:!|/P!%R>%4!%R>84!%R>`4!%R>'4!%R>/4!%Q{$4!%R>5!sA+!|/S!%R>a4!%R>Z4Q!yJ;!%Mf:4!%Mf:4!%Mf;4!%Mf:4!%Mf:4!%Mf74!%Mf:!sa0!%Hn:4!%Hn:4!%Hn;4!%Hn:4!%Hn:4!%Hn74!%Hn8!{QP!%HN%4!%HN84!%HN`4!%HN'4!%HN/4!%H3$4!%HN5!sA+!{QS!%HNa4!%HNZ4U!y/;!%Cv:4!%Cv;4!%Cv:4!%Cv:4!%Cv74!%Cv8!s_0!%>~:4!%>~;4!%>~:4!%>~:4!%>~74!%>~6!zsP!%>^%4!%>^84!%>^`4!%>^'4!%>^/4!%>C$4!%>^5!sA+!zsS!%>^a4!%>^Z4Y!xl;!%:-;4!%:-:4!%:-:4!%:-74!%:-6!s]0!%56;4!%56:4!%56:4!%5674!%564!z=P!%4n%4!%4n84!%4n`4!%4n'4!%4n/4!%4S$4!%4n5!sA+!z=S!%4na4!%4nZ4]!xQ<!%0>:4!%0>:4!%0>74!%0>4!s[0!%'E:4!%'E:4!%'E74!%'E2!y^P!%&}%4!%&}84!%&}`4!%&}'4!%&}/4!%&b$4!%&}5!sA+!y^S!%&}a4!%&}Z4a!x5;!$~L:4!$~L74!$~L2!sY0!$yS:4!$yS74!$yS0!y#P!$y3%4!$y384!$y3`4!$y3'4!$y3/4!$xp$4!$y35!sA+!y#S!$y3a4!$y3Z4e!wr;!$tZ74!$tZ0!sW0!$oa74!$oa-!xIP!$oA%4!$oA84!$oA`4!$oA'4!$oA/4!$n~$4!$oA5!sA+!xIS!$oAa4!$oAZ4i!wW8!$jh-g02<3!vJ'g02=M!vcC!+e+3!vp%!+gs$O!-s^%g02>hS61p,1SQ5ZO2S62Q27O3g02?H!sp&3HWF!yX&6Q1NQ2@O!-yb-2Q26!s5,!sG$C!w8$2g02@]!sk:13O!-t}-!/Al$!/=s+[Q1\Q5PO2S63!sq&B2!sq727Q3o!se%3o!s^'lO2S64O2S65!sa$CF!vL^Q3H!-<2'1Rg02DdS66g02E@S67g02EkS68!sL-!uC&7!z;,S69g02FCS6:!z2&68Q2sQ2!s=$hS6;Q3HQ27g02GJS6<!zT$7O2S6=!tI,!vR&!sD%!t%->O<Q32g02GdS6?O1g02HPS6@Q!s3&I0S6AQ1D!s3%NS6B!s3+lS6Cg02JPS6D!s;'K;S6Eg02KZS6FQ6Fg02L:S6Gg02LZS6H!yL%MES6I!tu,Jg02MhS6KQ!s<%!tm-LO4g02NOS6MO7g02NoQ!t;&Q6GO2S6Ng02OQf0f2Q6<Q2yg02PCS6OO2S6PQ1K!s9&cf0f2O2Q6OO3dg02QO!tM%f1O3O4S6Qi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q69f0i2<7__arith!s<$<O4i2=7liafas!sO%=Q1RQ66Q67Q68!-B'+GQ4tO1S6R!x\%!wd'1N!/JJ$6SO2S6TQ!x_4Q6;!xA5>Q6RQ6S!xJ&6SO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q6C!vg,EQ!wr$Q6GQ!wh$Q6LQ!wS+!sv$4Q6MO7Q6NQ6Q!v@%!v4%!v''Tf0!ux'!um%O@g02Qng02S;S6Ug02SWS6V!xL$DO2S6WQ3Hg02T7Q4;!|a%2sp!|f1O6S6Xg02UPS6Y!s`%Q27Q27O4S6ZO4Q6UQ6W!v-+6XQ6ZO4O2!#5T$!/Zx,p+052!'LN$!#6r$1Lp+053!/?9+3fO1S6[!/?4$6\O2Q1Tp,1S!,q5&!s]:58O1S6]!s]&^!/U6%pO1S6_!s_A0O1S6`!s_&a!s_&yO1S6b!s_@!y=%!s\$c!s\%6!sq$d!s\AbO1S6!/HD%6f!s_%5{O1S6g!s_@2MO1S6h!s_&i!/Wg&p,1SQ47O2O1S6j!sh=6S!s`&k!s`&ZO1S6l!sW=2H!sW&m!t905>!t9%n!s`=5Z!s`&o!s`&!x@$pO3!uQ9\!sT&q!sT%2qO1S6rO!#<`,!s$%!#@YN5!'g,%5!'g,85!'g,`5!'g,'5!'g,/5!'fj$5!'g,5!sA+!#@YQ5!'g,a5!'g,R!wi/5Q!}6B6Q!|x$!|p76Q!|Z$!|R76Q!|?$!|776Q!{y$!{q76Q!{[$!{J76Q!{<$!{476Q!z~$!zm76Q!z_$!zW46Q!zI$!zA9!si17!uv=7!uv=7!uv=7!uv=7!uv=7!uv=7!uv=7!uv:7!uv;!}7P!'f8%5!'f885!'f8`5!'f8'5!'f8/5!'eu$5!'f85!sA+!}7S!'f8a5<!}7^9!yv=:!yv=:!yv=:!yv=:!yv=:!yv=:!yv=:!yv::!yv=!sg1;!uY=;!uY=;!uY=;!uY=;!uY=;!uY=;!uY:;!uY9!|OP>!|O&<!|O9;!|Oa=!|O+;!|O0;!|4%:!|O6!sA'!|OS?!|Ob@!|O^=!yY=>!yY=>!yY=>!yY=>!yY=>!yY=>!yY:>!yY;!se1?!u<=?!u<=?!u<=?!u<=?!u<=?!u<:?!u<7!{mPB!{m&@!{m9?!{maA!{m+?!{m0?!{R%>!{m6!sA'!{mSC!{mbD!{m^A!y<=B!y<=B!y<=B!y<=B!y<=B!y<:B!y<9!sc1C!tw=C!tw=C!tw=C!tw=C!tw:C!tw5!{3PF!{3&D!{39C!{3aE!{3+C!{30C!zp%B!{36!sA'!{3SG!{3bH!{3^E!xw=F!xw=F!xw=F!xw=F!xw:F!xw7!sa1G!tZ=G!tZ=G!tZ=G!tZ:G!tZ3!zQPJ!zQ&H!zQ9G!zQaI!zQ+G!zQ0G!z6%F!zQ6!sA'!zQSK!zQbL!zQ^I!xZ=J!xZ=J!xZ=J!xZ:J!xZ5!s_1K!t==K!t==K!t=:K!t=1!yoPN!yo&L!yo9K!yoaM!yo+K!yo0K!yT%J!yo6!sA'!yoSO!yobP!yo^M!x==N!x==N!x=:N!x=3!s]1O!sx=O!sx:O!sx/!y5PR!y5&P!y59O!y5aQ!y5+O!y50O!xr%N!y56!sA'!y5SS!y5bT!y5^Q!wx=R!wx:R!wx1!s[1S!s[:S!s[,!xSPV!xS&T!xS9S!xSaU!xS+S!xS0S!x8%R!xS6!sA'!xSSW!xSbX!xS^U!w[:V!w[-!/r\2S!v[=O6S6s!w$1Q2W!t7$!wq$p+05B!v+%!/j+0!sI%!s~'+05T!/j2,!sC,!s?$!x=$3;!s3%1!s3$<!sL-p!sL/=Q!t^++05!/hV'!sx+!/JN,!v,%!+CT01!-?w25!/h_D!#5T&!uW5V!uW/U!uW2V!uW'U!uW/U!uW2V!se,!uW7V!uC/V!uW6V!uWDX!uWF!}^P[!}^&Y!}^9X!}^aZ!}^+X!}^0X!}C%W!}^6!sA'!}^S\!}^b]!}^R!yW5X!yW/W!yW2Y!yW'X!yW/X!yW2Y!se'X!yW8Y!yC/Y!yW6Y!yWD[!yWH!u/-Z!u/'Y!u//Y!u/2Z!u/'Y!u/8Z!ts/Z!u/6Z!u/D\!u/D!{^P_!{^&]!{^9\!{^a^!{^+\!{^0\!{C%[!{^6!sA'!{^S`!{^ba!{^S!y/'\!y/'[!y//\!y/2]!y/'\!y/8]!xs/]!y/6]!y/D_!y/Df1!u+,^!u+']!t^&E!s?&_Q5gQ2VQ3K!wF$!0M',!+Jf'1O1S6t!w|0^!wm$7!sp2!+7A01Q!+=U'6uO2S6v!t6&!sr'g02V0S6w!sw=5o!ti05!+Fp$6x!sf+WVS6y!t_N!+=G+6z!t\'!st,Y<S6{!stK2!+D;/!+I&&O1S6|!t3,}!u6,2bO1S6~!t;+ZbS70!u1M!s|-71!u1'!st,\FS72!u1N!s%$!-Tp/2S73!/=o%5P!s~+]jS74!s~S!s%%43!t+-!t0&5Q2VQ4p!xq/_LS76!t0/!w8KI!t,5!$?^'!$6V+!t7,`jS78!t7-!|7,!#6DS!$U9%5!$U985!$U9`5!$U9'5!$U9/5!$Tv$5!$U95!sA+!#6DR!$U9a5!$U9R!xJ+a!#3}+!#3a1`!z#6bQ!#3C3Q!#3>$a!sT8!#3>'!~;'Q!#3+$!sT9!~i4Q!~d%!sT:}!}42Q!}}%!sT9!}b4Q!}]%!sT:!}83Q!}3%!sT:!|\3Q!|W%a!|W3bQ!|$>Q!{{%a!{{84<Q!-/pY5!-QL%5!-QL85f!|2a!-QL'5!-QL/5!-Q1$5!-QL5!sA+!|2S!-QLa5!-QLR!-/L\5!-QL%5!-QL85j!w:a!-QL'5!-QL/5!-Q1$5!-QL5!sA+!w:S!-QLa5!-QLR!-/L\6!-QL%5!-QL85n!w:`6!-QL'5!-QL/5!-Q1$5!-QL5!sA+!w:R6!-QLa6!-QLR!-/L\6!-QL%6!-QL862!w:a!-QL'6!-QL/6!-Q1$6!-QL5!sA+!w:S!-QLa6!-QLR!-/L\6!-QL%6!-QL866!w:a!-QL'6!-QL/6!-Q1$6!-QL5!sA+!w:S!-QLa6!-QLR!-/L\6!-QL%6!-QL86:!w:a!-QL'6!-QL/6!-Q1$6!-QL5!sA+!w:S!-QLa6!-QLR!-/L\6A!w:&?!w:9>!w:a@!w:+>!w:0>!vw%=!w:6!sA'!w:SB!w:bC!w:SGQ4Hg02bI!u_$!v%++06?p+0!%qk$!tk'@Q1yQ4pQ2F!sF$!/%B$2cg!wH$!sa/@p+05]!sa/AQ5u!sa$J!sF$O1O5fP!sz&RQ66Q1D!$aw2g02eDS79Q1Df1O2S7:Q!$g1+ebS7;!$b-6g02fFS7<!$bJ8!$ba?Jg02fjS7=g02gQS7>Q1DQ13O2S7?!$bn%S7@!skA7?!$cN+2<O2S7A!sa+BO7Q3BQ6FO1Q!to:!t,O6t!$dU'O7O8!$dY:i2>4__x1!xc$>S7C!ti$!$nJ%f0O2S7DQ29f0!t~&E!#e&$!sE%!w>$FQ29f1!t>%2!yp->S7Gf0!zt$p+068O2!$eh$i2?;!$h`%_de!$iD$?O2!{K-Q1UQ5gQ22Q2V!x~%2O2Q3K!|Q0!%oW$6@O3!y}$h4Q5g!yC<Q!y4,Q!y/9!w9Zg02i[S7!wD+!wA$3\O2S7IO3S7JQ!yF$j>S7K!w\$!$mf$!sG$LQ10Q1cO1O3S7M!xv+NO7S7O!xyC!zjBQ7=Q!td25fO2S7PO3S7Q!t;+R!ygBQQ6KQ!tk+!y_?!yW%!yT&7D!-8f%0!v'&S!/2b$7TO2S7U!yX+Q1Uf1!th&VO2S7WQ29Q7V!/+z%!yd/f0p!#cu$4S!y`'!yQ+1!vz%1Q5k!$v2%4wO2S7XO2S7YQ2oQ2oQ7XQ5gO2!#6o,3g02ja!#4^%CO1!#4,%CO1O2g02kCS7Z!t&&!sJ73g02kfS7[!sh9O2Q!sA+D!sA+DO1O2Q2yQ!t%2E!sH+E!$bB$!#:}M!%dk%6!%dk4yQ1=f3!15X32!#_b/!15#57!$h]%7]!sb7!16&4!sA-2cO1S7^!sy3!t'/_!t'&`n010!s#$20!/<V$!#<r[!%f`'6!%f`/6!%fE$6!%f`5!sA+O3S7a!#<uP!%fca6!%fcP1!y?0F!y?+F!#3@$bg02lCS7cg02ldS7dg02n2S7e!t{&Hg02o>S7!y9%g030HS7g!sw${Q1Dp,1S!s0%Q2q!s9'!-ja%!s4%+06F!sH'!v^-!$@1$6FO3!sC'F!s=&!s6'J!s6'32Q1DO!14u,O3O3g030eS7h!s0$22S7ig033;S7jO4S7kO3S7lg034ES7mg035SS7!,CB7!s%X6RO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88Q1oQ4tg036aQ4wg037og039=S89Q7nQ!sQ%:g03:KS8;Q5fO1S8<O2S8=Q8;!,,A'1O2O2S8>O4S8?Q2{Q7dg03;YS8@Q6Og03<gQ8>g03=YQ!v[+!tQ%AO1S8BO1S8C!#:,$8DO4S8E!sl%Q7mQ88Q5<Q4tQ8=O4S8F!s@+g03>gS8GQ89!s%$:Q8DO2S8HQ8<O2Q1]O2S8IQ1f!t?$HO1Q8;Q27O1O4S8J!sm&8@Q34g03@5S8K!sG'!sO/L!tX-HQ5fQ3K!u:&!u,%MO1S8NO4S8O!up+@gS8Pg03B5S8QQ!tp&:Q8;Q1xO1O2S8R!tm&SQ1f!~R$1Q!1TJ%8TO3S8UQ8Q!t>&6uO3S8VO2S8W!tZ-S!uO:X!uO'!u/'8P!sr$8Q5NQ5|O3S8YQ!su%Z!w'1N!w'$!tx'5t!tx%[O4S8\!sr1GQ8[!u7&]Q1fQ!u&%^!s}&_!s}-]!tt:`!sw1:Q1x!#qA/!,3=,8aO3S8b!t'&c!t'-!s\$4p!wU'!wP$dO1S8eO4S8f!v#3!sY%5t!sY-!sT$gO1S8hO4S8i!y'/Q8KQ8eQ!s@%jQ32Q7dO1O3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8!x1$vO3S8wO3S8xO3S8yO3S8zO3S8{g03CAS8|!#6$&!%lZ'Q7Yp+01k!%-A&!#?@,22Q5ZQ2s!%/W$8}!}9%~O2O2O8Q2_Q6@!1&e$90Q90Q2!#8K$?Q90O1S91g03DUS92!tA&I!%#;$g03E[S93Q!#7L$KQ!#7GRGQ!#7G4H!#7G$GO3S94Q!#7J-H!#7J1H!#7J:Q7hO3Q7iQ7jO4S95Q88O2S96Q1oO2O1Q4tO4g03FeS97Q90f0O2S98!$=9%Dg03GGS99f0O1Q93Q95Q8>O2O3O2i2@2bspB012@O2eQ!#:L+Q7kQ8?O4eS9:Q7c!yW$lQ8EQ8z!#IU$p-0!s%2Q!%0Y$!%0_%{Q6?g03HDS9;g03I0S9<!t[%IYS9=!s1%JBQ1D!,<a,9>g03JcS9?Q1DQ4qO2S9@O3S9AQ!sd$Q!s?&pO2S9BQ!sx'KLS9C!s1%L5S9!tO%VO2S9E!sX&!}:&O2S9FO3S9G!s>'HO2S9HO3S9IO3S9JO3g03L^S9KO2S9!|J$6?Q9L!#L9&!wU$!#RZ'3MJS9M!tg$!s+-!%5j%f4Q!#Rv$3O2S9NO4S9Of2!sD'O4f1!s\@4O2S9PO4S9Qf4!s\,S9RO4S9S!#M_B!#Jo@!#S<$2!w>+Tg03MhS9Ug03NOS9V!tf$!s+$!#MH$7LQ1<O3S9W!#L?&!si%}O2S9XQ7P!v7%LO3!%7{&!#MP'!#UX9!v4$Y!#OkMg03OVS9Z!sB7f6O6S9[!ulB!s+$9XQ7!xZ$\Q7=!#Op&fO2S9]!#Mv'!#OU:!tK:7O6S9^!tKA!t=%!vk,0!$'L$3S9_!#O=+!vTCQ!vOP!t};8O6S9`!vJHV!xY-kO2S9a!s@&!#Y3%!}?$b!s:047O2!s1':O2O3O3S9cO3S9dQ!s-%eQ7=Q!w4+S9f!w7T9O6S9g!w7B!t5%!v|'S9h!w#G!#U>W!%E4'2!s%O1!s%Q!1gY$!s$_S9iO2S9j!v6$d!v6+k!w+;:O6S9l!vR\!s|:;O6S9mQ!#_O/!#Zz@3P:S9n!zH$?!|P0!#4o&!|U$oO3!uO$T!|]'8!s$'!#Xz@i2A4__x!#OO$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__p!#`3$Di2E4__p!s^%Ei2F4__p!s^%Fi2G4__p!s^%Gi2H4__p5!s4$Hi2I4__p6!s4$I!#<5A1KQ1Df1!#Y2+1Uf3Q5fO2!#Y923P]S9pQ25f!%R'$Uf4!#[;$9!1s_%2Q25f6Q26Q9qQ4!%ez%S9rQ!s\%8!s\%Q2of4!/8~$9s!s-&t!#5v%u!sj%9!sj$t!sj$S9v!sm%w!#\;%9iQ2of5!s`$O2S9xf!si$yQ25f=Q29f4!#cH$9zO!%TQ$2f5Q23O2S9{f6!#\Z,!s+;12>!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!#^'$!#BH$2S9|Q4!v,$42Q4>O2S9}!#^L%!s4%~!sB%p,1SO2S:0Q3!$K?$,2sp!#Eo$6Hf6p+044p+048p+04<p+06>O?!#^W-!v4$3Q7kQ8DO2!s1'>O2!#BO5EO4eS:1!#BO,FQ8yQ!#GA-!&>\%Q5gp+01og03Q7S:2Q1DQ5g!yI+Q5gf0O3i2J1z!z#$J!#ekG!#bdB9UQ!#c<'!#b`D!tX%1Uf0!#b:$:3Q:3O3!#b#-O1!vI061Q5gQ8~O2g03QUS:4!s6%!#gx_!#fCC!#eUH9W!#eUO!#e5$!#dx'7X!#dx<XO2S:5!#d{/3O6!#L5$!#L,-91Q!#Kx2Q96Q5<!#I{'Q!#Il+Q!#Ig0=!#Ig$!#Ia;F!z8$6!z8-JQ8xg03R8S:7!sQ'p,1SQ3\Q1U!$D/&22p!#]/$3!~N$:8!xY&9p+03U!#JI'Q!#l{q!#9R93O6S::O7S:;!xc,@!wuC!#7v$S:<!tw&25Q7!#t|$:=Q7F!#4%3DS:>f0Q3^!x/,3!x+/S:?!zo&!%X|`JQ6KQ7I!|~B!-za&\O2!%X|&!s+$=S:@!#Ni1!#9K%!td3!#L0<2!#KR%!xI$AO4!#L,1!#K[+:B!x:C!#F8g4O6S:C!}dBJ!#E50:D!#E5S5O6S:E!t5H!#E5':FO7S:G!#Ad\kQ9[O7S:H!#ALG!tN&!#AD-51!-&u%!#A4&!{\FA!{b%!#@R$!#@J$!yD3!#>]$2Q26Q7S!#>H$:I!#>H$3!s;&45O2S:J!#?K%!#>E+2!#?#$:KO2S:Lf5!#>1$1Uf2!#@%$:M!/Sv+!u4$2!#>?3!#>,0!#=y/f0Q46Q!#=/%!%`t$S!#<}'<O7!}I1N!#4:/!#WK0STS:OQ9HQ9;!#Vf&H!#Vi&oO2S:PO3Q9K!#58$Q!#Uj&;Q9I!s<$!#Ur6!|c>3Q9NO4S:R!|\=S!#5pY9kQ:EO7S:T!#LVwJ!#H//S:U!#N@ATQ6KQ!$&:+:VO7S:W!#|B_7?!#|B,!s8'!#J;$9TQ9oO3S:XO3S:YQ7PO3S:Z!tL+!#UtA:Z!t|$J!#=|,!|QNB!|W&!yu05Q:Lf3O2S:\!$'4+!y[$]Q29f2!#G1$:^O2S:!00`$6f2!#<K$f2Q22f3!#GA$:`O2S:a!#<I%bO2S:cQ29Q:bQ:M!|CD!#GJ$D!|=$!|7%!#=a&!#F1,6!|</O:!#?aG!#?@$IO2!2?`%!#_L'!#?n=!#iz%2O3S:d!#?v=JO4eS:e!#?v,LQ8wQ6=!s|'!#Gm$!su'S:fQ:fO3!sn4L!sn$g!sn-OQ8vg03T@!wl$=!uC$T!$-j2F!~J%hQ:9!%u2&=!v}%Q1TO2!#Ef+!#<=;:A!~11i!#H3I!#H9'!{:$!#Y]%VO2S:jQ9TO3O3S:kQ9U!{j<:j!#gY$!{d$l!#H{G!{-%Q!#Q%,Q1UQ:3!v-%f!#u6$:m!zX&0Q22f1!tc$O2!zR&n!#IM&!z6%!$37$!yz$!$+T18!#|s%1TQ:hO1!s-$9!$'L$3T]!wV'!wS1G!tN%oO1Q1=!zX?Kf1Q3K!z=8!#kX-!/Vk$6IO3S:p!#G<-i2K1b!s3$Kg03U9!{W+:oQ3KQ94Q94f6Q!#N+$94!vL,7af0O!#UR$J!yF&94O2Q61!sM$!#np03KO1S:q!uK%rO2Q:4Q94Q:r!$5N~!$5N8!$:h0E!$9a'S:s!$:ej!#ZN/9!#@0-!$44N9f0!tn$S:t!#?J$!$:N'3!#Mn4Q:p!#5'$!z90!#7$'!wa%29!w;%O2O2e!#N-%!2Lt%!#LH-G!#LH%!#Yj$1f0O6i2L1H!sz$L!#5}MH!sj+!za;!sO&N!#NhAOO4eS:u!#5$,WQ8ug03VIS:vQ1yQ:9!}u$8Q6uO2S:w!uE$4@!s,&fM!y~I!#=3b!$:O&1xO2S:xO3S:y!yu+z!#<zAy!#<z1!y?H26f0!#4O$!tB%{O2S:|Q29Q:{Q7S!y?&!#Vz9S:}!sj%!vE$1y!y9%1y!%z5'@O2S:~!yE$!va'!#`?2!#DG$!#Dy:3KO2S;0!#Dy'!#De+S;!wI,!#D&D!#Cc[:U!#K%$;2!sg+:[!#@tWB012E!ut3!#@s$:]f5O2S;3Q:c!#?}F!#IH$f0Q29!{J%2<O2!#@8>!#IN/!wv':9O2eS;4!w^9!v}~!v}-9[Q:VO7S;5!#O$I!{Q%Y!$I`&uO2S;6O3S;7!|U$J!#O1V!whEf5Q:^O2S;!#fp&:a!tJ&9Q:M!#DzH!w{+9|!wqOQ:wQ:~!wp$:O<Q9p!tP&!#CS%SO2S;;Q8TO2!s<-HO2S;<!#?N$;=!#PQ&Q;<!u+&>!s4$;!#i[%!#6/5WO4eS;?!#6/,XQ8tQ!#]l5y!#]K$:?Q:@Q:NQ:}!#G0OS!#G0;!#Fi?X!tn$@!#Fi0sQ!#F3/ZQ8r!#Qw:!#3q,@!s/'C!s+$EQ!#3u$HO3S;AO3S;B!#Qg$!s^D:PO3S;CQ9FO3O3S;D!#RGB:Af1Q9NO4!#[NY!|8F!#z'%?!#y<$;E!s-$!#QH/!slHTQ7I!s^%;E!#9V+!#S5u!#vg$!t3+Q:E!#yuy!#[P$!#k9$!2g\%2S;F!v3H;F!#TR/O7S;G!ts+!wrgbO3S;H!$Qs&|O2O3S;I!#Ts29T!#L/%;F!#Ts$;JO3S;K!$,/$!xLM;KQ;6!xL%!s7&!tI+N!tI%L!#U6/!#U8a!#4p'2of0!#^'$;M!s-$f!0ZX'f1!#^'$;NQ;MO!#^a21!#v$%f4!$Z0-4O2S;OQ9zO2!t203!$&P$;P!vh$!#NN%4Q9{O2S;Q!#5z%R!#5z+Q!#5z%S!s4$P!u{%2!#vd9!#V4=!#8&'!#88%1K!#84;!#7{28O2S;T!t~%!#7e&!#7Z%T!t^+!#5j3ZO4eS;U!#5X,\Q8q!#u_/!&j,%Q5up+01_!#NT%5uQ!#NT'5u!#NT,!#uUd!s+%!$Y~'tO2S;VO3S;WQ9UQ;W!#SqG!tl,!#un$!sl$XQ;X!#unCuQ8~!#P;$!s1$!#ui~!#3wG!ug-!#3g?W!#v;[!$\J-!vF$Y!#Hc$;Y!#vM5Q!#v@^N!#v@E[!#NVA\!zq$Z!zq-_Q8pQ:vQ5uQ:9Q!#NF~!#NF7!wg+S;[!wjG!#N,W;XO2S;\!w]$X!#M{D;]!#M{,5u!x>%5uQ!#Mo+;4Q!#DK7]O2S;^!#DK$!#3N1^!#D&<_!w[$_!w[-`Q8o!#D&55u!#D&1;]!#D&O]!#D&X`!tn$`!tn-cQ8n!#w]8!#L7t!#Kp,!#>%9!$?|B!#Kq$!#U/'!#Ks_B!#t+6!#K|$;8Q9pf7!xb$9!#j<$1xO2S;aO2!#KxN!s+$F!$2$$!#U-%8aO2S;bQ!#[?2H!#kA$;c!#ZV&2!#L[A8!#7X/!z}3:O2S;d!t<$!z}3d!uB$!z}8c!y5$!#i|-fQ8m!#;M-!$wR-GO1!s0,f7!#;X%!sB,!#9q'!$PM'!#;fo?Q9UQ!$vC'!xsAS;f!t]+f0!tU%1!s>$gf0!tn&IO1!#;M4!uD-!$Tv1pO1S;hO2O2S;i!#;o$!sS,;i!#e3~!#e3?!#d/-2G!#d/,S;j!#e;w:!#e;OS;kQ!#e>1IO2S;l!#e>14!#<_2S;m!wq/p+06<!#l[1!#<rL!#6C$!|3$n!{u%1Q4p!#<}>e!#<}Af!|I$o!#S\0l!#S\0iQ8k!#E&/!%$L,G!$kg'GO1!#lc'!sB,!|[,J!|[;;fQ!{5%J!{5=!sv+!zr+J!zr4;kQ!w2%J!w2-;!w2[;nQ5t!w#Fh!w#Bi!w#$p!vm-!$`t'!2f8'!#5S%e!$@F+!s|$S;q!su4jO4eg03WgS;r!sw%O2S;sO6!s$Eg03XHS;t!sv/!$bh%?Q8{O3O4S;ueQ;ug03YUS;v!t/$!tN'IQ95O3S;w!s['j!s/'!$cW'!$g3'!$dD'!$dw&!$ea+!$f6&!$fl+Z!se4!$h+'!$hY&!$il&!sJ-!$jy'!$kq&!$l<'8?!w#'!$`m0!s$7S;xO3S;yf0O4Q!v9+IQ95Q;yO4S;zeQ;zg03ZiS;{Q1!%w2+6LQ6\O2S;|!&^'<6LQ6^O2S;}Q6_O3S;~!sG6aO2S<0Q6bO3S<1!sG6cO2S<!&Bh$S<!t17fO2S<4Q6gO3S<5!sG6iO2S<6Q6jO3S<7!sG6kO2S<8Q6lO3S<9!sG6mO2S<:Q6nO3S<;!sG6oO2S<<Q6pO3S<=!sG6qO2S<>Q6rO3S<?!sG5!&fX%Q!${t$<@O2S<AQ1!uJ$B!sU<i!sU&CO2S<DQ1!t+$E!sU52|O2S<FQ1|O3S<G!sG6}O2S<HQ1Tp!#4U$O3S<I!sN6~O2S<JQ1TQ;!%-K$<KQ66O2S<LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<WO2S<XO2p+01GQ;{Q;~Q<Xp+01CQ;{Q<1Q<Wf~!s1$3Q<Vfz!s1$5Q<Ufv!s1$7Q<Tfr!s1$9Q<Sfn!s1$;Q<Rfj!s1$=Q<Qff!s1$?Q<Pfe!s1$BQ<Op+06!t4%EQ<Np+06B!s4$GQ<Mp+06A!s4$IQ<!ut$@!s4$KQ66p+06?Q1RO4!s$?!v\,!|3$Q!$l`'L!$l`SH!sH&7aQ!$lI-I!$lI1I!$lIH<YQ8:O2!}h1;}!tr&<Y!$vH,oO1O2S<Z!sT3<0!sT-R!sD42!sr65~!sr%[!sT44!sT7G!sT%\!sT46!sT64!$1U$<]!sT48!uL7Y!sT%^!sT4:!tX7>!sT%_!sT4<!sT-;!&qj$<`!sL4>!sL-8!sD4A!t@1GQ<^Q1]O2Q<`O2S<a!sW4D!sW4Z!sW/b!sW4F!sW1S!sO&c!sO4H!sO-C!sD4J!sD-D!sD&6!&,71!s$3S<deQ<deg03[DQ<Y!#3J%{Q6V!$_Y$\RS<eO2S<fQ!&{k$<eQ6[Q8:O4Q2{Q!s=0]Q<Z!s=6`Q8R!s=5!%cs&<[!sY6eQ<\!s=6hQ<]!s=6SQ<^!s=52HQ<_!s=55ZQ<`!t]6\Q88!s=6QQ<a!s=6iQ<b!s=6sQ<c!s=6~Q8C!to61Q8DO4Q32Q<fO!#>JAS<gO3S<heS<iQ<hQ;!15+$ZQ29p,!%r>:!s%~!s%C2DO1O1S<jO1!s${S<kO1S<lO2S<m!#k<%!#bK&2qO2S<nQ29Q2qQ!sJ%oO2S<p!sM&3~!vX$!0yS,jO1S<!s]$rO2S<s!sv/!#7a$2S<t!$$m%I!$C9$<uO2S<v!tI0:pO2S<wQ29Q:p!$4[$<xO2S<y!tp1Fp!$9y$O2S<z!tw$!s8'Q1NQ<!t]${O2S<|O2S<}!sc1J!sc-~!sc$!s8'Q!s[$=0O2S=1!#>7$=2O2S=3O2S=4O2S=5O2S=6O2Q;{Q3ZQ<m!#Kf%:<Q!$Ww1[!$Ww0!#zX/!#T,k::Q7NO7S=!$lvH!$:J/!xH$=8!#S+&!$[#G!$Z|'f1Q7TO2S=9!#Rz$<l!#Rx0!#pH'!$fp%!v/5O4Q;{Q<pQ=6!s/$nQ<o!vCy!#z@@cQ7=!#ZQ,::O7S=:!vmI!#lt%H!vbYQ26Q4;f0!#v$$S=;!z`'of1!#u;$=<!vt;X!#_j&4_!y~~!y~/!#k4E!%M4,S==!vaI;HQ6KQ!zE^26f0!1S7&=>Q29Q=<!zM=!w9$!vZ$O2S=?!vd;!z[&sQ=5!~H$~Q<r!~H241!'DK'!+D\$!wL~!wLP!~<%40!%XC,!~{Vq!se,!wYY!tO$2!~|&q!{-;~!vc>!wK&vQ=!s/%tQ<u!wK2!#9H$KQ2<O2!s0$p+06A!#6x~!#6x-!%]>/B!#6@UE!v?'2<!zn=!#<1$K!uW=!vF&yQ=3!s/$wQ<x!vF4!$N|/L!#^~$KO3S=@Q2EO2Q=@p!%\2$!vY~!vY,!$M2/:s!vYU!$L2$!vY$E!vY?Q=@!uS;!vU&}Q=2!s/$zQ<|!vU6F!vO&Q2IO2!s5,p+06?!vL~!vL/!#jC/!}yM{!}yRS=A!w%/!#iu$!}u${!w%7S=B!w++!v5+!vAB!w:%=1Q6!#>3$~Q=0!w:6J!w:1J!sw->!w:7Q=AQ!t\/J!t\-!sc>O4!#X53!#DY-g03]`S=C!#X#%M!#X#SI!sH&:pQ!#X#-J!#X#1J!#X#H=DQ86O2S=!#3<$Q=EQ<lO2!#I41=CQ=DQ87O2S=F!sO&F!sO>AO2S=G!sO&G!#8F$!sO8BO2S=H!sO&!$K%$!sO9MO2S=I!sO&IQ!3vT,!sO2dO2S=J!sO&J!zn%!sO8gO2S=K!sO&K!sO'!#TN2S=LeQ=Leg03^jQ=!$C`$V!%]G$O2S=MQ6Y!%]U%86Q<lO4S=NQ2{Q!s@07!s@&O!s@4AQ<qO4S=P!s@4BQ2<O4S=Q!s@4MQ2EO4S=R!s@4dQ<{O4S=S!s@4g!s@&TQ32Q=MO1S=U!#R/1=VO2S=WeS=XQ=W!{j%eQ66eg03`9!zn&N!znTJ!sH'!#8y,!&p4$6J!%]r1K!{&2K!{&HQ=UO2S=YeS=ZQ=YQ;{g03aHS=[!#kc%M!u2&O!u2TK!sH&=@!tv0L!tv2L!|zJ\Q6Yg03bVS=]Q2yQ8YQ34O4S=^O4S=_Q25Q!u'-!sU$Q!sP&QQ!%[9$8TO3S=`!s^&aO4S=b!s^?V!sP&cO4S=d!sP?U!sP&eO4S=f!sP?^!sP&gO4S=h!sP?b!sP&iO4S=j!tvA6OO4S=kO4S=l!#S,%mO2S=nO2S=oO2S=pO2S=qO2S=rQ;{!~+&5rO2Q26Q5}Q7X!$lo&!#;u[!#NbQL!#FLV!#NQ'1UQ=<!$BI%!#NOBa!#>To!#M^KIQ7=!$>b,!u]P>Q!$0w$=<!$E;$7X!u]:!#MH,a!#<:3!#7]'!$$\$=\!$F8$=s!vW&!t3's!t3,O2eg03cbS=t!sV$YO2eQ2yp-0g03dmS=u!z4&=^O3g03eJS=v!zU-g03fTS=w!sL-S=xO4Q!sv%=xO2!%ph,101eQ=_eS=yQ;{Q=bQ=q!z],!46{&!$4r0K!%6U&=z!$J:$={!/qx$=|!%CZ'!uM%|!$<G$7XO2g03g1Q3mO1S=!%@`&3!|+$~g03gVS>0Q1Z!sn%>1!tN'Z!sr%27!s?&!s4+_!$7F0S>3g03hGS>4Q5k!t?$S>!wB'5k!sl+!s?%6!s4'YO2S>7!so18g03i8S>9Q1\!%d}$>:Q!'nb%\O2S>!{g+]!#<m$!tk+<!so1=!sN'!s\$>Q66g03i`S>?!t$%f1O3pB0000i2M2Ha!z>$MS>@Q!sS$Q>!z-/MS>AQ>4!$@o$ZO2S>BQ!20J$27!s7$!s1&62O2S>C!tX1DQ!uD%3VO2S>EQ!u9+3V!u9+3W!vp3F!tV'!t~$3V!t~,!tx'G!sH&!ss&!sh/!sF$H!tF&!ux%IQ>;Q>>!t>&23!t>3J!t>01\!t>5K!t>0!sh0!sF$L!t>&5lO2S>M!u^,5l!u^+64!tF3N!tF05l!tF5O!tF0!sh0!sF$P!tF&44O2S>Q!tF,44!tF+45!tF3R!tF044!tF5S!tF0!sh0!sF$TQ>0Q!4@\&>U!z-'yO2S>VQ!|;,z!tI3W!s_$!4C%%>X!sN'pO2!s\-q!s\3Y!u]'wO2S>Z!u]-w!u]+!|o%[!s_1\!u`1w!u`5]!sH'6!uX1^!x@'PO2S>_!x@-P!x@,!y`4`!x@1P!t>5a!x@1!y`4b!tF&2HO2S>c!tF,2H!tF+2I!tF3d!tF02H!tF5e!{$1I!tF3f!w_$!#6n1a!$x{-S>g!w}$!si&>g!wz0!#7S4c!sc/!s`$!u+1Q>0!0&`'>h!v|'Y!s|/5b!u_3i!%Um8!$f~2!%j%%Q;0Q9GO3!$tQ%!#>0&!$fk-!%9PD!s=9!#@uE!$aF/XQ:X!%-D&>j!#iW&!$L>A!t3G!$A`-1!%[E+>k!t24@O8S>lO8!tDC!%BP,!#lJm!%;s%X!$D[&>mQ9^!$gg[:UQ9`!#Z#J!&9-19]O3S>n!tW+o!%^VH!s+$!$ON-C!#C>%B!$OT?1D!|1'U!%]C$!%33$!%&c,!{W$:]!{I'p!|,&!#CH$!$e+$3!$eb$>qO2f5O2S>!2@0+!s6%sf7!#T]$;Of9!#@I+Uf4!#AO%!|U/!s+2!#E&&!%\0A!#f`'d!$zq$3^Q46p!$ds,6d!~e7d!~e4f2p+04Xp+054p+06ZO;!#F;$i2N9__sat590!$^;$Ni2O!s9+!%=%$Oi2P!s9+!$f%$Pi2Q!s9+!$Qm$Qi2R!s9+!x;%Ri2S!s9'1!%P#$Si2T!s9+!$FJ$Ti2U!s9+!$Eh$Ui2V!s9+!#H6$Vi2W!s9+!+&i$Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[!s9+!u4%[i2\!s9+!u4%\i2]!s9'2!u4%]i2^!s9+!u4%^i2_!s9+!u4%_i2`!s9+!u4%`i2a!s9+!u4%ai2b!s9+!u4%bi2c!s9+!u4%ci2d!s9+!u4%di2e4cstr!s4$eg03jDS>tQ!#Hh%!&~F&DQ1^Q27O3S>uO1S>v!s<'!yD2L!#9h0wQ1UQ22Q1^Q1VQ>w!#8|%x!%9A$!s6&!&9j+g03jeS>y!s@'Q><!#Lw+61!t<4M!t<1z!t,&{!#<X$>{!#:T/g03kLS>|Q!sN&Q29!uK&2S>!$$e$!s7$!t66N!t61~!t6%?0!}_%?0!sk$!t6-l3S?1Q!sN&Q>u!vK'!|l5O!t$0?!|o%!w/$!ss,YS?3Q!sA'!ss+!tu6P!ss14!sX%?4!ss'Q1VQ!s<'!sh9Q!~K4Q1DQ>t!#M1'?5!y$,7X!y$%?6O!&>J&5!&@]$2Q7XQ1V!s\,7O2Q7Y!xW,S?8Q>y!sF,9Q>[Q25Q>7Q29Q7!$jn0S?:Q>|!sS,;!sJ$!tK$!#ch$!s4$7Y!wT%7Y!wT0S?<Q?1!sc,=Q?6!t{&?7!w/-S?>Q?3!sN,?!sN,7YQ5k!sN,@Q?7!s=&!v:$!#Mp+?A!v;,5Z!v;&B!v;'!sN$!v<%5ZQ1V!s^-CO2Q6!{n-S?DQ>y!sG-E!#Dh%!s4%F!vI$CQ29Q62!s:$!ud,GQ>|!s_-HQ29!tZ&!vJ'5Z!t:$Q26Q!+Du$!sd-IQ?!+E<,?JQ?B!vK'C!vK0KQ?3!sO-L!sO,6!%mx$!sP+MQ?C!s>%Q1Df5Q6<g03m?S?Ng03meS?O!uO'O2Q?FeO1S?PQ!$[E,!sA%S?Qf=Q6<Q?NQ!sY%!y9%Q>[!sY$R!#<?+8!~:$f8!sH&S?SfE!s`0!~t%Q><eS?TO1S?!$r<+f@!sc%@!sK&S?V!#\b'!#F6M9=!s+$>!%-6$?W!#FM,!sF%G!%-Y&!sm$!vc%X!%/?$?YO3S?Z!#dx%!#Fv:!%-c,!%Z1$Of4Q9RO4O4!$1Pv!%'Z2}O1O2S?[!#Bc&?\Q9[!#D<E!s=8g03nFS?]!teU>kQ9UQ6!$s/'6S?^!#E&H>j!%Q&+!%'p$>kQ7?O3S?_Q?[O3S?`!#a5+!#FcX!&/iI!&YZ'?a!%eD\`Q:V!#zwK!#z}'IQ1DQ8TO2!%4#%!$wH'?b!#G{~Q1!&`[,3O2S?cf4O2Q>ug03njS?!1Dp%S?e!#?N-f4Q:`!#:;'!#??%f!}\$ff5!#6=+Q25!$qR$9!2aI&!%}}$!%}:&!sp$!#b>'!sZ%!s+8!#H$M6!$,1%eO2!$FL$fC!#>d%gfCp!$<d$6efDf2fIp+055p+06[!#G`&!s+$?i2f2H!#DJ$fi2g2H!#CO$gi2h3H!#Fq%hi2i2r!#D\$ii2j2q!s2%ji2k3H!#F]%ki2l3H!#F}%li2m3H!#GE%m!sk'n2H!x=%ni2o2r!t'%oi2p2q!s2%pi2q2H!#FN$qi2r2H!#D_$ri2s2H!#D~$s!tn't2H!#E^$!+NL$3i2u1q!s1$ui2v2H!te%vi2w2H!td%wi2x2H!tc%x!s+$!+Oy$L!#ir8IO2S?h!#gK0?h!x3,O2e!#hu&`!#im'Q!#ih+aO3Q!#ic/Q!#i^+aO3S?i!#i^'?i!#i^5beS?jQ;{Q=dQ=p!#i^+={O2S?k!t`&=zQ6u!t`&S?l!#90;!#9,1;0Q9I!#8:3S?m!$|Ko!$r/<9[O7S?n!#Ty]^O7S?o!#T|N!%i>+?p!%:WYB!$}<B25Q7Ff5O2S?qQ25Q?cf7O2S?rQ!#U$34!#U$0!~lL!#Sh8M!#Sh/!#Sd%M!~d&4Ap+04]p+06CO!u`%!~^&S?s!yI2!yR@J!yG$S?t!s:&?t!yS,O3S?u!yUN!%zlP:EQ!%y|?[Q:FO7O7S?v!ykC!%|5Q^Q!&AT?`Q!&@d$S?w!#<7ZkQ9gO7S?x!sg[l!%S<$?y!{uI!%-0$!#<h,z!#<hY!{w1B012G!s+$H!s+$!&<G?!%{Y$3Q!%{N&4Q!%{C$S?{!sB&6!#58%>q!#]`$?!#wW+!#<Z%?|!&<3+?}!#^<+9sO2S?~f9O2S@0Q25f;Q9zO2S@1Q26Q;S!#<sV!&:yMMO2Q46Q9}Q9~!%|K-!}H/9p+04=!}R'6CO=S@!$zl0!#:37HO2S@!&?d$S@4!#:6'@3!#8T+O2S@5!#:9&8V!#:96c!#:9=cO3S@6!#:9'@6!#:95deS@7Q;{Q=fQ=o!#|q,{!t`+1z!#;p+Q=}Q=~Q>1Q>3Q>5Q>8Q>:Q>=Q>@Q>AQ>BQ>DQ>EQ>FQ>GQ>HQ>MQ>NQ>OQ>PQ>QQ>RQ>SQ>TQ>IQ>JQ>KQ>LQ>UQ>WQ>XQ>YQ>ZQ>\Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ>dQ>eQ>fQ>hQ!#ly&!zD,!$'V2!&#X>:AO4S@8f3!&V=5:R!s=/S@9O4S@:!#m>~Q!#m8%xO3S@;!#l#2!#kzG!#=UZ>m!#N70!#j+$S@<!#3F[!#9f2!yc$;aO2Q!#iQ-:L!%OH&;Of6O2S@!$$D'Uf3!#i'5S@>!~1Gf0!#hg1Q1zf!}V$Wp+053!%:5/N!s+$O!s+$P!s+$!ue%R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$eQ>t!#|9'@?Q!#dI+y!#Kj'Q1z!#cx$!sN+@!#[3,@AQ>y!sA,B!#c|/@!#W7$Q@@!#cS/S@CQ>|!s[,DQ!#cI-!s[%6Q@@!#Z~0@EQ?!tS-F!#by,z!#Z}-@GQ?3!sN,H!sN,@@Q1y!sN,IQ1z!s='DQ?5Q?8Q?9Q?:Q?;Q?<Q?=Q?>Q??Q!#^t1?AQ?DQ?EQ?GQ?HQ?IQ?JQ?KQ?LQ!#[w0Q?PQ?QQ?RQ?SQ?UQ!#Z,0!zd,!#AR-:O!%a=3!#Z6&?WQ;0!#YP&!#HM&?Y!#ZT2!&5A%rO2S@JO3S@K!sf,!#I%+!tt$?XQ9FO3S@LO3O3S@M!#ZT'!#ZV=!#4|05!s6D!&?[$5O2S@NO4S@OO4!&d]3!sj4NO4f5Q:A!s,$!sJ:P!sC$!#6&'!#\+G!s=9!#Z\V!%Vw%ZO2S@P!#Zg2@Q!#AvH9X!#Zg2@P!#]?%50O2S@RO3!s6&2MO2S@S!&>R,!#6sY?\!#{BH!vI:!#]9I@;Q9UQ!#\uM!stAS!w$0!#F\Z`Q!#]</!#[n+!#[pTi2y4__x!&[M$y!#9z>!s%%?BQ!#[_'@T!#4?$f!#[O&5Zf5O2f3!#[L,@=Q!#\-,f4Q1x!#[~-3O2f6!sU-!sv%5Q27O3Q25f:!#As$f5Q3\!3@''!s:+!#\,F!#\3By!#;?2ZQ?gf6fCf5p,1SfDf;!#[u%1lp+055O!#;=$!#Ek%!s+$!#Y+$g!s+$!,%T$i!s+$j!s+$k!s+$l!s+$m!sJ-n!s+$o!s+$!'@9$!#ZL$!#xT$s!sz-!#Zo%!s+$u!s+$v!s+$w!s+$!#ZXESO2S@U!#ZX0@U!#ZX68U!#GE6e!#GE=eO3S@V!#GE+V!#GE5feS@WQ;{Q=hQ=n!$E825u!#;&%X!&I@$@Y!ts,X!#G[^0!t%'!t=&5u!$5/-@!yO2!#H3~!#H3@!#G?~!#G?';VO3S@Z!#G??!#F0r1Uf2!%J7$!#F7,!#EZZ@Xf@!$-s+!#EZ~!#EZWd!s+$eQ>t!{7,[!#E`+5u!#E`+@X!#E`$!sN+\!#E`-]Q>y!sA,^!#E`0\!#E`%\!#E`1_Q>|!s[,`!#E`0\!#E`%\!#E`1aQ?!tS-b!#E8,X!#E`/cQ?3!sN,d!sN-\Q5u!sN,eQ@X!s=&!#E`~!#E`D!#fZ1:P!#E32;0O3S@f!s='FQ?Y!#x:F!#C<&!s6'@8f3Q@9!#x?]?\!%}YH!#@TaZ!#@TQ!#b3<!#?`7!#3:i5Q:]f3O2!#>q/3Q5t!#>q$?ff4!#sg0!#^P%f3!#>]53!#>]A!#4&AZQ!#s;&!#s6,!%ef0!s+$!#>:~!#>:g]O2S@g!#>:1g!#>:7^!#>:6g!#>:=gO3S@h!#>:+h!#>:5heS@iQ;{Q=jQ=mQ;{Q>VQ26Q;b!#=l$!$aD`!&jr,!#oWF!%mj'!$aDN:!#YL,1!%jv%!y]4D!%:J/]O!$cyo!$#:Ya!$#:3!$d4P9!|Y&1!%my$7!$d3:!%:1+!un2!zP9:O2S@j!vg&!zP'j!t2,!zP-b!zP7i!zP>iO3S@k!zP,k!zP6jeS@l!zP$lQ!$|e$25Q?kQ?lO2S@m!u%&!'Hu$2S@nQ!,M0%3oGS@o!tF+1TQ={!&MP&6OO3S@pO2S@q!#sF7Q!#:;:!#X6%sO2S@r!#Y',IO3S@s!#:0&!#:p4;A!sB&S@!#t'&!s/+!t'3tO2S@uQ!su<@J!#{C+S@v!su3!s/,v!#{a,@w!$s71!#u@c!#Vb@eQ!%?>/!{pA!$RG$!'2n&!#<OD!#uYP7@!#vz$!&piF!#v[Q[!#v[@^Q!'8A_9k!$Ta0!sdQ7@Q9g!sdE!&jlD?pQ?zO!'4|,!#4F6S@x!#4I3!#vjH!#va>6Q1UQ:K!&;V$!$Is%7SQ:!#ac$9p!$$?$Q26Q;N!#v],4!s8&!#v]&!#w9'!'3G&7Q!'3<$Q25Q9x!$UV$5Q;Of;!s0%26Q27f6O2Q29f6Q!5|~1Q!$%=$6Q22f7!$po&@y!$WB&!#5z%y!#u&-!#@c7!#@uO!s+$!#w`/S@z!#N6&!#wS'!#wP31P!#wU4!$&%&>S@{!#;?/;{Q@nQ@p!%3]%!#;B2!#Gw%!#36'!~3APQ7=Q;6!~`+!#:h8Q@n!'#Z0g040G!#8}+{Q3KQ!$'lF!$'CO!$&DD!$%ED!$$~D!$$_J!#>H$:ZQ7LO3S@|!#>C1!$$j~!$$j6?{Q?}Q@0Q!$#V$1UQ;RQ1\!$=SX!$#^AQ!#~t0!z7&67g041\S@}!']Q'3K!|h&!%a3%1\O2S@~!,b#+@}Q2sQ26g0426!s]+!sU'6>Q3KQ1\!&qA&\O2SA0!,b+e7=Q7L!{JD~!{J'SA1!,b#&Q1=!#3X%>wg042XSA2Q1<f0O2SA3O2Q29QA3Q1UQ>wQ!&l[$O2p!+l?$g043B!sd'zQ!s_%1O2SA4O2SA5!sb$4!sb$z!sb$SA6O2SA!$QJ%!sG21\!t'%SA8g043iQA5QA7!sL4Df!$p&$6Q1\O1SA9O2SA:O2g044R!sZ$5Q6<p-0QA5O2Q1K!s1%QA5O3eO3Q6:!yw&29!ss/!s4$Q1Dg0458Q29f1f0O2O1i2z1!#iZ$!'>~$6QA4QA4!x0&A4O2QA6QA:g045V!z|,!s%,U!u%0!s19U!sS&!s{$g04!y5&!s1$_Q1U!t[&4O2i2{1m!s]${i2|1n!s1$|Q>zQ>z!tb&>zO!'yy&!s=$O3eQ:qQA9g047C!zf&!uy&sQ2s!tc:2m!sv&2sf0O1O!&&_$6!{#&A0O<OBO<O6f0O4QA8!#e@6!#e4$!#eF-!#e@-!#dP-!#dt:!#dhf!#Ge4@J!#G0+!sB,@s!&[bH!#w8$Q!$-&-O!$T&w7!#N_0;J!$t6&A;Q!&[tL!'-;%!s2$A;Q7!']0+!#CZ[!t>A!'S]$!'^w$X!&]z$A<!tA&SA=!$EL$A>!#D~]!#wiE!&[C,!wAX?!w$U!'0?0O!$SIb!{+65!#;O%!'$J&2!$fv/A?!&ZJ$9f1Q1UQA?!#6P'Q25Q?~!'9m$5Q:]!$sz&>sQ29f5!#E//f4!sN%9f5Q9qO!$t0a!#kX+!#D?%f!#8t%JO2p,1SfHp+04Zp+056p+06\O:!#<w,!$2E~!$2EKi2}3Hx!#<#$}O2i2~2Hx!wj$~!#5h$O8O4SA!3,{%@5!s+$!#UV%Q!#UQ0@4O1g047hQ2oQ6u!#Hx$1!#U`%!#;A$Ae!#WM18VO4SAB!#Wx4k!#Wx=kO3SAC!#Wx'AC!#Wx2SADeQ=le!%T%3g048H!s{/2{Q6V!s~%O2SAEQ=^Q2{QAEQ=a!s/'c!s/'e!s/'g!s/'i!s/'kQ32QAE!%Ih2SAFO4SAGeQAGQ7cQ6VQ6VQ<eQ1DO2SAHQ2mO2SAIQAIQ6VQ!s7$p-0f0!sM+p-0f1g049WSAJ!+3S%6YQ1=Q2mQ!&Bt'!%L@$U!%L@SQQ!%NL4!3Wb$6Q!%NL1R!%LT1R!%LTGf1!#Pb$O1f!#=w$301si311kn200112z000121130131!s:&2!s:&2z12|!zD$2SAKQ6Y!v?%Q6Y!v:%Q88Q1oO4Q4tO4SAL!wS$I!sN95<!sN+M!sN=IQ1fO4!&Uq+SAN!sS=HQ5!sS$KO4SAO!sN&!s/+!sW6S!t+4P!u%@N!u%+Q!sN=]!s{4R!sS=:Q1xO4Q4pO4SAS!sN?5t!sN+T!{B$IO1SAUO3SAVO3SAWO3SAXO3SAYO3SAZO3SA[O3SA\O3SA]O3SA^g04:bSA_!+;J&!6EA,!&#t-1Q!+9w0SA`O2SAaQA`!'~a%8}g04<3SAb!#C;%8}O2SAc!#SIf!#J}$@P!#J}B!#M,,5Z!'T23Ad!tZ&!&a\t!&qZ'!#i9$!v;%eO3SAfQ!&pN41oO2O3SAg!#aKH!#An$gQ@P!&qD-AfQ!t0%h!#B&+!#>'?Q!#=V'2of0!tr&iQ!&q$&2pO2SAj!2=}$Ak!#Z]'Ak!%H9$1UQAi!s\&l!#='%!&by%2sp!&NM0O:Q!#5_CP!#5_SL!#5_5!-uT$6L!#5_1M!#5_1M!%[5HAm!%Qa$An!+'U-O2SAoeQ!s&'7cQAIQAKQAMQA]Q!|I+!{s&d!{s%QAbQAcQ!z2~!yq85<!yq%p!yqOp!yq+!ycV!yY%Aj!2E@$Aq!yO,q!yO%!yD_An!'e%-O2SAreQ!s&'!wO,NQA\!wO,1U!%$q&1^O2SAs!$6^$At!{R%Q1VQ2oQ3]!'qk+SA!$+T%AvQAsO!'r,,SAwQ1UQ>x!sj$!#YD'2s!#7s'1SAxg04=USAy!#TA&xO2SAz!#5Pl6L!#5PM!u2+!#5U2{!%+`&!ua%|!$1\'p!%+M+1^!uw%!-I$%!sP%}!$1^,A~!%+M&!sB$B0!$1_/A}!#ZM%}!$1_0B1!%+J&!s\%2!$1`/!s\%6QA}!$1`0B3!%+B&!s\%4!$19+As!$1a-B5!%+B&!sO%6!sO-}p!%+B-B7QAs!s>%Q!%2}$!%3N2S!%3N4!%9%;T!#Ll/B8Q!%9%-B8!uz&Q61!s3,!$+6'>y!s;'!%8yBU!t419!u[&:!w1%B:!w10Q>|Q!sI&Q!%8iAV!s~1;!s~&<!wS%B<!wS0Q?1Q!sI&!%8d?W!s{1=!sX%!wr,Q?3Q!s<'!%8_>X!sn1>!sX%B>!$GZ+VQ!s<'!sh9Y!%8_:!~K'B!$Y$,A!$:F,Av!wz%!sN+!$Y$-BAQ>y!sA,!$Y$0B!$Y$%B!$Y$1BCQ>|!s[,!$Y$0!s[%6QB!$Y$1BEQ?!tS-!$Y$,Av!{c0GQ?3!sN,!$Y$,B@QA!$:F+BIQAv!s=&!$:F~!$:F-fMQ?TO1SBJ!vC+f!%VK$fH!vA&SBKfU!sL&L!sL,!%X9$fP!sL+M!$Yt>!s%2!$#577oO2SBN!s:06RO2SB!$ZS&@u!s/'KQ!%4t&!#`20!$Z~+!$ZN07pO2O3!sd'r!#`s+?W!sk'!t[+!'=n&9H!sX+!sk&qO2!$$h,!s@%!+Ad'!%VV'CQ!$[7$!tn0!'ipFPf2!$ZU5!$[#$:O2f:!$iG,!s21!$>E0:!sZ&8O2SBP!#Tc$!+A79!sa;7O2SBQ!s_$3!s_:!sO%6O2SBR!tS6!$]0&9O2SBS!#V:&!$JoY!$[7J!%9;%aO2SBT!$[B<y!x{$?[!$[4,SBU!$%2Z!'un8<O6SBV!t}HbO2SBWQ6KQ!%Z8'SBX!$B\~!#M&-!s2$B!'Cp%6LO3!%:[5;FO3QBW!vN0Y!#g@v!$;V$@R!#GDG@R!vR0O7SBZ!vR~Q!#k61B!'Bf&!x5&!|B$[Q9o!#K~$P!vh89TO3Q@RO3SB\!vk+!vh}!{W&!~h$!'}|'B^!zs;=O6!z5~!z5%!}O/?_QB]!yl0_!tLC!t&@?[!$cO/SB`!vy}B[!zcHB[!'JS2Ba!#n6_>n!#Pe+9T!%c8$Bb!#P]MBb!~E%!sl+>n!su'!~p$;FQ7?!+Po&!#rg+SBc!$5o-!#n}]yi324__x6pB0132i334__x7!s4$3i344__x8!s4$4i354__x9!s4$5i365__x10!s5$!+C\$!$g=?!s%2!$g@'5Q!$g@':!$fi125f;Q!73z$^O2SBd!$O^-2oQ1Uf!+2_$!#O-+!#Ep'f5O2SBef;!sv0!#Ag%:O2SBfQ29f!#J/&Q!%EY19Q24!%EY36O2SBgf<!sy7;O2SBhf@!sq-f;!sa,7O2SBif=!$i?3<!$i?&QBhQ29f;!$8F0!tY$1fO2SBjQ1Uf:!s3&!#\b+Bk!ut1!sN$Q2of;f9!v8/!s$%!tJ%!s+V!$j=A32!s+$3!s+$4!s+$5!s+$6!#sf129f!#Q0&l!vY&EO2SBmf8fEfLfSf7p!$9;$76fFfMfTf=f4fKf3fRf2fYp+02=p+06lOE!#Xg-!s+$!$Sp/i373H!%fa$37i383H!%eg$38i392r3!s2$9i3:2q!s2%:i3;3H!$SO$3;i3<3H!%es$3<i3=3H!%f;$3=!sk'>3H!%ft$3>i3?2r!sR%?i3@2q!s2%@i3A3H!%gT$3Ai3B3H!%gt$3Bi3C3H!%h<$3C!tr'D3H!%hu$3DpB!$U~~!$U~C!#bs?Am!+%u8O2SBneQ!s&'!#\b+OQA[!#\b'p,!'F9$>wQ3KQ:qg04?8SBo!#[W%:q!$UH&QA!#^9$=!$Rz/!#K|-:QQ;1!$JuO!%17D!$EqD!+0`B!$<:$!+0`n:\Q!+07$:c!~T&:b!$;c$!+/nZN!|s&4Bp+06D!+/n3!xlB!'xd1O2SBpeQ!s&&SBq!xj1ZQ!s80PQAY!#g1,tQAwQ1{!#af'AxQAyQAzQA{QA|QA~QB0QB1QB2QB3QB4QB5QB6Q!#]41@?Q@AQ@BQ@CQ@DQ@EQ@FQ@GQ@HQ!%-}1B?QBAQBBQBCQBDQBEQBFQBGQBHQ!#UM~!#UM:QBJQBKQBLQ!#TeL!#Sg:BO!#S,+!%/{-!#T/'F!#Rg+!%/}3!#UE+BQ!%/F$!#S6'SBr!tB3!#U_+J!tT39BO3SBs!t<+!%19>BN!u$+!#VY5f!#Tm/!#TkJ!#RU&!#Tp6BSf9!#T],!s21!se19Q!#S|$!#T_;!sW6R!#TU=9Q@N!t564Q!#Un&O4SBt!#4oB!#Rz\mQBXO7SBu!sgC!#P]D!#OB~!#OB,BTQ:x!#Ny$!#N`dB^QBV!#MhD!#LdD!#L7,!#HU&SBv!#HVb!#HN$!#HF$!#H>$!#H6$!#H#P!#G|'4!#G|+9!&,c$!#cb+w!%/]%9f!#k/&SBx!#H#26!#H#5Bef:!so/!&~`$8QBdO2SBz!$qJ/8!%1='Bg!#GC${!#G[-Bff?!#GQ-:!sP$i!#H&/!#Gk&!#GG&!#G5$8!#G$%|QBj!#G'+j!tx2|!#G'%:f8!#G'FSB}!#G$z!#Fz,BlQ!#Ff2!#Fa;OCSB~!#='-!#B},!$sQ,3!#D}$!#E8$!#Ec$!z,$3;!s+$!sb$!#F0&!s+$>!s+$!st$3@!s+$A!s+$Bp!#E`,p!#EY~!#EYkS!#EY8C0eQ!s&'!#?[+QQAX!$#f3r!$#f~!$#f4!&X_'!#5SF;L!$#PhNO2SC!5SV+C1!$#PhN!$#P-C2eQ!s&'!w9,RQAW!#Cn2@Y!#Cnb[Q@]Q@^Q@_Q@`Q@aQ@bQ@cQ@dQ!%,31!#Cn~!#Cn~!#Cn3!#B['!$R0+!#AX'r!#Bd2Bs!%-#'O3!$R@<!#?Of!#?0~!#?0t;V!#?0<!#=U~!#=UNBwQBxQByQ!#<;35tO2Q!#<1,!#:N~!#:N$Q!#9u~!#9u~!#9u~!#9u-]!#9u93eQ!s&'!#5b+SQAV!#XP3!'ok$;hQ!#XK';hO2SC4!$4|l:!&Q:'!$4|E2V!$4w3C5!#;Z^!+L^B!}S%:yQ:j!#i{%!'}bQ:|!#X^&{!u4$!'}`C!xEE:O2SC6!'l;-O2SC7eQ!s&'!xC,TQAU!xC4!'kS$!xC%C4Q!v_a;!,=1G;W!v_\;\!v_&;X!v_dC6!'kh-O2SC8eQ!s&';r!vT%O2!'j%84@ZSC9!#>j&m!$NI%ALQA^O3SC:O3SC;eSC<QC;Q6<Q6@!$NA$C=QC!wy$>Q1KQC=g04AfSC?Q2Lg04C3SC@!}U$GQ8gO1SCAO1SCBQ6OQ2{Q2y!s/,34!s/?32Q2y!$FO-SCCQ2{Q1?Q<eO1Q97Q<eQ8>!$-|$!s<2=!s<8!+fB'CD!sD6N!sZ1!sJ8[!sJFe!tJ8h!#>U$!s<&O!'T;5SCEg04DMSCFQ2eQ<gQ=VQ3lQ!$JdOMQ!$Jd4!56=$6M!$Jd1N!$Jd1N!$Jd:O2QAFO5SCGO7Q!y-%HdQCHg04E_SCIp,2fxQ2LQC@QCBQCCQCE!u5&A!$ZW$!u7NN!u76!-m{$6N!u72O!u72O!u7;SCJQ7h!$Lv$Q2!5mu%6PQ2gg04G0SCKQ8;Q7\O1SCLQ2{Q<eQ7n!$G2%!s4$<[!s/&88!sF,4o!sF+7nQ4p!s40q!s40r!s40s!s~,`!s/'^!t/'!t8'<b!s8'h!s/'9g04H?Q5P!zk%8;!#Sm'!{;$M!sN'e!t:,7t!tH/7u!s40v!tV,_!s/'a!sk'GQ8:!&ug%!sW+z!se0{!s40|!s40}!t%,]!s=,80!sK/81!s4+8:!sT'Z!s8'R!s8'\Q32!|C%3!s$aSCNQ2{g04IMSCOg04JY!,aa+CM!'^g$COO1O3SCPQCAQ!'3{$!'5V'!'5E'!'54'!'4{'!'4j'!'4Y'=TQ!'4b13H!$\g%<kO1O1SCQ!'`A$!sJ0!#Ni%!sB8K!s=84o!s=9p!s=9q!s=9r!s=9s!s=9t!s=86R!s=87!to97!to97!to97!to97!to97!to97u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!yl982!s=93!s=94!s=95!s=%!'<r2!s$cSC!|f%]Q8Y!s/&=`!s8'V!s/'U!s/'^!s/'b!sJ,32Q=]!~2%S!t%1!}W$!$q2$=]O2SCUQ!'7f$!sh%8V!u^%!s=0^!s=9Y!s=9U!s=%32QCU!#4n+SCVQCS!tK&AIQ<eO2SCWQ6Y!s4%QATQ8h!su&!s=/SQ8e!s=6R!,kw+!sB4QQ8[!s=6P!sY>OQ8N!s=6N!sY>MQ8=!s=6LQ8>!uu&W!#A$8XO9SCYQ;y!#F^&<Q6Vg04KeSCZQ6@!+-B$2SC[Q6YQ!s9,Q!s[$O4SC\O2Q1KQC[g04M4SC]!#?o+6O!#?r%!#B/4CJ!#@c'^Q!+/Q&8QC\O3dQ6Pg04N;SC_Q16f0O1Q16f!4S~&KQ16f2O1f1f0!+4~'A2f3f2O2!s/%!,,K$C`!#js-QA2f!+ZI$!s/$0O2!sc&6f3O1!sA$!#lS&CaQC`!sB&4O1!t$$!sB&g04N!0KT&3f0n20!$yk&12!s-%0i3E2b!#Xe$Ei3F2b1!s2$!%=r$|SCbQ!uM4CapB113E!s+$!%<k$|SCcf0Q1<Q2fQ1TQ2eO1SCd!%3w&eO!%4o&A2!sK%!uO$Q1<QCdO2O3d!%:\%LSCe!86Z&f2Q:2QC=QC:!s+$!#KA&!$jO$S!$jOSOQ!#DX4P!#DX$O!#DX1PO!#DX0P!$jOHCff0O3i3G1l!vc$GSCgf1QC?!yz7^O7f0O6O!-]x-5g04O=SChQCfg04PHSCiQCYO1SCj!yU$25Q2xQ!%$Y$!88[$4QRSCkg04R`Q<gg04SnO2SClQCj!#|y$4O3SCm!wE$=Q1L!yl%SCn!+0n%U!z='o!#],,3!tY%U7SCp!%#b%QQCfQCYO4!-2C:S!#GM%QQ2gO5SCq!-2F'!+'~&!uJ$VASCr!uJ&sO2O1g04WISCtQC!se%g04XVSCu!sJ&vO!-Sw$O4!#rx&!--4$!vT/QCh!y+&T!y+TP!y+6!0]z$6P!y+2Q!y+2Q!y+JwQ!x+0!wS+!wJ+!0]r%SCx!wJ2Q!wE+RQCw!wE@!0a_%6!0a_$SCy!wE5wQ!w8%QCtQCw!s|&!v~9!-8,O!/96%6!/96$SCz!-80,7]f!-64$SC{O!-67V!/95'6!/95/6!/8r$6!/955!sA+O3SC|!#yP,!-67E!/98a6X!|k%}!#7#&!x8%!#zt&SC~!w#&!/9>1!{'1V!{'T!#S7%QC|!zo0S!zo2S!zoID0!zo=C}O3SD1!zf<TQD0!zf5!y%-!zL'D0!zL-D0!sb%!zL4!v60W!v6TS!~;6T!y4%S!~;2T!vJ2T!vJJ2QCjf1!vJ5!y%+Y!~;&D3!vS<UQD2!~;@W!|p&U!|Y%D4!|p-!vm&2!vm/!$p7%!vm2!~3PZ!tA&!7}}$SD5Q!}wZY!}w+W!}w0W!wN%V!}w6!sA'O3SD6!}wQ[!}wb\!}w$D7!}w:D8!}w8!za+Y!zaTU!za6!5fV$6U!za2V!za2V!zaJ9QCjf3!za51Lf6f1O2QD7O3SD:!z^<X!uT&Z!uTTV!sH&D6!u@0W!u@2W!u@J;!|45D!-Jn+!+CZ&D;!{r/;!u8%!{r4!v&47!v&$!xu%!/?H%SD<!v3<Y!v3&[!v3TW!xa6!/B%$6W!xa2X!vG2X!vGJ=!#3U?!/Dw%6!/Dw$SD>!va+5!va'=!va/=!sS%!va0!#3SO^!t?&!8'V$SD?!#3SZ]!#3S'[!#3S/[!v]%Z!#3S5!sA'O3SD@!#3SP_!#3Sa!8'_=SDA!#3P7!zR29!zR-!5lp%SDB!zR<\!zR&^!zRTZ!}_'!'lW0[!z>2[!z>JC!}_6?!y|+!+M7&DC!y|/C!u8%!y|2!uT-]!uT&_!uTT[!}$6!/CK$6[!}$2\!uh2\!uhJD!}$@!/FA%6!/FA$SDE!v&+9!v&'D!v&/!u+$]!v&/!|~P!5ji%6!5ji$SDF!|~[!5jT'6!5jT/6!5j9$6!5jT5!sA+O3SDG!|~Q!5jWa6!5jW=SDH!#=P8!ys'_!ys&a!ysT]!ys6!6dd$6]!ys2^!ys2^!ysJI!|]6F!yY+!+Uj&!u7%b!u7T^!sH&DG!t{0_!t{2_!t{JJ!{//!s`$`!{/1!zr9c!zr&a!zr&K!uV+=Q1T!#vl$DLg04Y_SDM!sP%!$$d$!%4V/_!&~>/1g04ZgSDNQ3KQ1Ug04[dSDO!/:J+!wu%`!wu%_O3SDP!$Jl13SD!#Wy$O4SDR!%jl+!wR/!tz2!wR+c!wRT_!wR'P!wR0`!wR2`!wRJSQCL!wR+S!vS%CPO3SDT!wUB!/D]%6!/D]$SDU!uY+>QDLQ!wH%b!wH7`!wH1Q!wC'Q!w>5!/D1$6`O3!w;5!11}$!5$7&ef0O1QDRQCbQ!#bI&7]QDL!#bA%7\!#bA17]!#bA'DL!#bA/!#<L&M!sM$\Q!9&+%<!sj$dO3QDLO3Q:2Q1=QDLQ1=!vA;!5l>%6!5l>1@f0!v=&d!v=7b!v=M!5kf$6b!v=5!v:+012KSDW!#Y`%O6!tz;!$$S&!6oJ$SDX!t}+?!vf$!t~$cQ1TQ>g!tcA!6n[$6a!wz7Y!tf'!}T%!#9bPe!vQ$!un%<SDZg04]2!shC!|N%!0g/7!wi$!t#,!wO4c!,lW/D[g04^PSD\!v$&!ur7d!ur%cO3SD]!uu/SD^!sX$!%Lt-D_f0!$8h+!$8k5!,pHJ:lQ9UQ:k!$=~A!x{$!$F=%!t@&!{w%:nQ:mO3pB!$D_+!,o,$ep!,o,3!sY&D[!vM,g04`0QD\O1O2Q!,ny'c!xb%e!uX&7CQ!-|<&!w5$[O!,hq8!sa&!'5u%cg04aH!t&&O2e!,$Z%61QD_!+\W$D`!u>,!%El$!wV/!0xc$6!0xc/!s^$!,ns3D`!%E\$D^!sF$g04ba!wu0O6!t4,D_Q63!sV+63!u_$OHSD!{:Tf!|h&eQ1TQD[!|h+D^O2O3g04d8SDb!z^%D!/b^%g04eZSDc!s<'O!zl'kQD_O1O4O3O<SD!|8$b!67CE6fO8SDeg04g8!|]T!6[d+!7%K+p+06g!|]4e!|]1f!#3J>!/LE$6e!#3J0SDgO2SDh!|E'!&2b6!'A@p!'@yD!'@ZQ!,z4&!$PwW!&5r/SD!'ux6:\Q?qQ!'@F9!wE,O!%+48!&5_CSDj!'@I'g!+g7$Dk!%x?1gp!$yN%[p+05!~/$]!'@L0Q:2Q2mQ3KQ2m!$ER%!yC3f!yC1l!&,j'!&7r%012|!xs2!x|7!&<J~!&<J~!&<J'l!&<J$DmQ!&<J~!&<J$SDn!vk@!&<M3!yt%4!-Q@%!wv,!&<czSDo!'=F-!~k$p!'=I:!zE+S!'2q&!zO$6]O=!#9o0!uA$Df!&9e$Dq!u-$eQ3lQ1@QDhO2SDrg04hXSDsQ3KQ!#42$tO6!{+/g04inSDu!7HIF!#5z$O8SDvQ!{?,!#:+$|g04k=Q!+v/$1DQ3!%dp$FQ1GO2O4Q2{Q6W!sE+!|>$!6-k$!s>0!5yB2!sC2J!sC?!5`L0!sC2!5U#0!sC2!5J>0!sC2!5H/+n!$17$6!$171SDwO3!wM%g04lR!uR&QDw!s;%!$d^8!,O|r2!}SJ?!#7s3!}AZ!#7e4;3!-:j6!#5c-xO2!|ZMf0QDk!#7E;6]!,yK8D!t7$yeQDye!w@~!w@-!,y0I!#5_$!,xox!,xe'Dx!%5p+!w0Qp!w0OQDqQ:~O2SDzeQDzeO7O5QDuQDv!#4=%3eQDrQDtO6!wJ9!#JN2!%,+$:Af1Q@9O!&?HZ:U!&s3G!&<~,!|:F!%Sp%?Q9TO3SD{!x-t!'Z`$3O2Q>r!|O'f!'2D$!x2Q46Q65!#7Y$3oQ3np+01k!x4$!x/1OESD|!9J_B!#IT%gQ1TQDfO1QDhO3O8SD}g04mfSD~!#f2L!1B5%6!1B5$SE0!#f2Z!1Ax'6!1Ax/6!1A]$6!1Ax5!sA+!/T]R!1Axa6!1Ax=SE1!#f/2fDQD~!vfDk!vf&i!vf&2!#X8'E!$3T+!vwXj!vw+h!vw0h!#M%&!vw5!sA'!vwSl!vwK!9Oe,EO3!w+17!w+&m!w+?!,Rg&4!{2&h!{2$l!#[J@!6<-$6fO3SE4!#[M3E5Q;{!we;!6>J%6!6>J$SE6!we+DQ7]QE5!wf]i!sd$i!wR&j!t}5!wg&E4!wS/SE7O4O2SE8O<SE!,M`$!#SZ@QE5O8SE:!x%9!6>b'SE;Q2rQ!9UI&!v~&n!#aJ6l!#>@/E<!wDA!3-B$6l!#SD1E=O2SE>O3!9VY6!y[;SE?!y^3DO3SE@!ya01LfF!#z$,!6@U5SEAO2SEBO2SECO2SEDO2SEEf4Q;{QE9QEDg04n@!x>U!#Xl$g!#Xl'Q!#Xg$g!#Xg'fQ!x/$3SEFQE8!1E+$1CQE8!#g7%CQE8QE8O3e!s5'F!s5%O?!tj$:QECf0!s1$?QEB!x@,!x,'g04o]!xK&n!vz%QE<QE>f2!%Q,2!%'K1!+'l+FQ9HO!%'54!#BB+!-gLC!#<s?!&Sc%aQ9bO!$s'$!&u8'!%&ZB!%D99kQ:C!sd/@!#=aO!%QR,26Q=<f0O2Q:\!+FZ'!#=B9!%Q8,f7f3p+04bO!,{C/!#Uj7Q!#>d'!wI5!+Og/!wI,SEG!sP&EGQ!%JLMQ!%Ia-O!/94-!#BnD!#Fw@{Q!+M'-!w}C!&x^S!#W3E!'Ry%0O2SEH!/7p$E!+i5$!/7eE!+-_A!so&!/77}!/6tGA<!&\m$EJ!uNK!/5aA!so&!uNO!t8:A=Q!/2p/!yDG!#[va!+0p6B!&{HE1!/d''f1O2SEKf2O2Q9rQ9wQ9y!sB&!&[|$7!+/}g!s+$!#[q%!#I9$!#[X/!#:W%Q2sf6O1f7!+Pe$Zp+04^!#3J$!#[Y5f5Q2sf4!#<$$L!#[\%!#o2$DiQ!#d6,n!'}Y6n!#Ob&bp+05!#rz%!#d3Rm!#>40M!#d3'SEN!#d63QDnQ!#^^0n!'t~<!tm+!u{-!tr%!#^[6E<!#^[$EO!#^[/E>O2SEPQ!#^V$!#?D$Q!#^V0!'%C'f6Q2sf5O1O2QEM!%Dy$ENf6O2!#fL3!y^0!#7W4@JQ;BO!'3$9rQ;D!%@B>!%Zl/Pf2Q@O!#7W$N!#7EgEH!#7EI!#=CEEH!#=CT!-ELbEH!#5U%R!-J@'!-G3I!%3L%F!-J@'ER!#6:+!#5GX!vBAj!t30!&lPG!%}@,!vGW!xQ%7!ue1!&+8$B[!-mR/ES!vRNESQ7L!xV2O7!%D{f!%lp1!#7?'EK!'w7$6!/>n$2p!-HB%!-GU-6!+'C$ET!'41$!sV&9qQETO!$LL&!+bQ&7!-HW&8!s?+27!&mH$9f7!%z'&!~h+5f6O!#ce&7Q22f8!#5=0!7Uj$Q1UQEUQ1\!%\i%!%ymD!#8z<y!#Dk2!#5Y'!#8a,f3p+021!#5a,!+Ah/!u6&ELQE!&H@%EO!tg%eQEPQEQO6O=i3H3Ha2pB013Hi3I3Ha!$oT$Ii3J3Hc!&$x$Ji3K2v!s2%Ki3L2w!s2%Li3M2a!s2%MQ;{QE@QEA!'D$%2!#N%,D!,zE$EV!,zE,SEW!sJ3^O2SEX!,zE$EY!sD3aO2SEZ!,zB$E[!sD3cO2SE\!,z?$E]!sD3!wn$^!,z<$E_!sD3iO2SE`!,z9$Ea!sD3kO2SEb!,z6$Ec!sD3mO2SEd!,z3$Ee!sD3oO2SEf!,z0$Eg!sA0qO2SEh!,z&$E!tP$jO2SE!t<$lO2SE!t$$nO2SE!sl$pO2SE!s[$r!t42<@O2SEs!,zF$Et!sA/31O2SEuQ1TQAsO1SEvO3SEwO2SEx!#P\%!sk'CO2SEyQ1rO3!x9$rQEx!s/$WQEq!$8K%!#S3$j!1^]%!-}6$=f0!xD-!}}$Kp+01eQEVf<Q6\Q6<!$qS$Q6\Q3!#ZG&6!t&$YQEp!t&3^!t&16_!s|/aQEXf<Q6^!s|-^!s|3[QEo!s|3a!s|2b!s|/]QEZf<Q6a!s|-a!s|3]QEn!s|3c!s|2d!s|/YQE\f<Q6c!s|-c!s|3_QEm!s|3f!s|2g!s|/UQE^f<Q6f!s|-f!s|3aQEl!s|3i!s|2j!s|/QQE`f<Q6i!s|-i!s|3cQEk!s|3k!s|2l!s|/MQEbf<Q6k!s|-k!s|3eQEj!s|3m!s|2n!s|/IQEdf<Q6m!s|-m!s|3gQEi!s|3o!s|2p!s|/EQEff<Q6o!s|-o!s|/!ss2q!ss2r!ss/DQEhf<Q6q!ss-q!ss-O4!s$3!u'$tQEw!t62<@!|y2!x{/6aQEsf<Q<@!t6,<@!t6-g0511Q1=Q!~b%!$HU'j!$HUSf!sH&E4Q!$HU-g!$HU1g!$HUGg051OQCNQ3!#e8$1QEvf@Q31O!1~]$=QEvO2SEzO6!v0,Ev!u~/Ev!u~'QEzQ1LfE!ss$f0O6i3N1!%YX$N!vx$!vo2C!vo2!x#/6`QEyf<Q<C!vo-C!x#0QE@e!#b%$f>f1g052Yf1Q33Q33Q6Pf0O5O2i3O2HrpB013O!t&$3!%{4'E{!s/%i3P4HAF!&5u$Pi3Q4HAF!&6j$Qi3R4HDI!sB%Ri3S4HDI!sB%Si3T3Hms!s3$!'+G$Li3U4__rc!s:$U!tD$Ti3V4Hinv!s4$V!';c$n211100001012!s/$0!$Nz$Li3W3Hf!u#%W!sSEX2HR!sR$X!sRC!s+$5!sL'0!sL-126000i3Y1e!u-$Yi3Z5Hacc!uQ%Zi3[4Hac!uK%[i3\4Hsok!s4$\i3]3Hfb!s3$]i3^3Hv!s3%^i3_5Hpin!sk%_i3`4Hsc!vg%`i3a4Hsc!vg%ai3b3Hbf!u>$bf0O1Q3AQ7bO!/YH-!0'$%!-=,,!-=?'!-=Q'!-=c'!-=u'!->/'!0#G4!->e'!->w'!-?1'!-?C'!-?U'!/},3!/|d-6O!/|d-E|Q!/|d+E}O3SE~O3SF0O3SF1O3SF2O3SF3O3SF4O3SF5O3SF6O3SF7O3SF8O3SF9O3SF:O3SF;O3SF<O3SF=O3SF>Q!/x#1F=Q!/\h1F<Q!/Uh1F;Q!/=&1F:!-Ha0OQF9Q!/-\1F8Q!-we1F7Q!-v/1F6!-v/2F5Q!-gg1F4Q!-`-1F3Q!-[c1F2Q!-Z,1F1Q!-T01F0Q!-Jw1E~!-Jw2E}Q!-GB-!wR,f0Q3AQ;qO1!-G%2E|O4eQ!-FqHQ!-Fl9F>O3O4SF?eQF?Q!-Fg$!-FW'E|Q;xO3SF@!-DD5F@O4SFAeQFAQ!-,A$!,Z>$!,X;&Q=_Q=rQ!,KD-!+`p-!+Mi-!+,V-!'nN-!'g01@mQ!'f?I!'dU@2!%rr:JQ9B!#nM+!sM;9BQ;AO3SF!#Z-=!sB,!'e`;!'_$ZQ@zQ!'Zg1A@O4QAAeQABeQ!'9h:Q!'8K%!%a?$!%a+&!%;L2!%`jL6OQ!%`j4F!%<3$!%\P'FDdQFDQ!%\K3F!%\K5!%Z|;Q!%Zw%_O1SFEQCNQ!%U,$CRQCTQ!%HT$CXO9SFFQF@!#|J%6<Q!%ED3!sF$O4SFG!#K}$C[Q!%E?1!u6&!%D{-FG!%D{$Q!%A99!%?15F!%?1=QChQCfQCiQFFO1SFH!%?#7QCkQClQFHO2!%>k&FIQ!%>K3Q!%>F0FF!$bW1!%>+7QCr!tJ&J!$cJ&!%=z%QCu!s@&KO!%=uHCwQ!u80FIQ!%;tB!ts5!%;Z7!tk-!%;Z%!tc:!$qxD!%;@0`!%;@&FLO4Q!%8IBD0!uW4!%6eB!uW5!%6e7!uW,!%6e&!uW4!tR'2QFH!%4{,FIQ!%4dB!tR4!%4J8!tR-!%4J%!tR2!v{ED5Q!vg$!%19<D9QFH!%/O,FIQ!%/;?D;!u56!%,e7!u5-!%,e%!u54!t@+!%,H>D=!t@6!%'D7!t@-!%'D%!t@0!vMF?!vM&!%$6;FIQ!%#q?DC!t{6!$~C7!t{-!$~C%!t{2!$~C/DD!s~6!$|?7!s~-!$wP%!s~-!uyFF!uy&!$y1CDI!ta6!$wG4DJ!ta/!$uq%!ta0!sf/!$uW2_O1SFMQ!$t<+FN!$t<JDSQFE!$n+$!$rV7!$r</FMQ!$q37FN!$q3/`QFM!$e3%7_O!$q31`!$q3'FM!$q3=_!$q3,_!$q3$FM!$q3'FMQ!$o@$`!$o@3!$n~0`Q!$n81DZQDaQ!$dQ&DeQD|QD}Q!$BmCE0!x`%!$?bO!$?H0`!$?H+!$<J,!$;Y4!$;?0`!$;?,EEf4Q!#S?&pB213P!s+$Q!s+$R!s+$Sp!#Rp,p!#Rh,p!#R`Gp!#RYGp!#RSg!tl$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ap!#Q_'n10212K12301021113Y1112|!ur$K!s+$!0b+P!3R6%6!3R686!3R6`6!3R6'6!3R6/6!3Qs$6!3R65!sA+!$DSR!3R6a6!3R6Oei3c5EX2!,2j$3ci3d3CFq!s3$di3e5C590!zm%ei3f!s5$!xj%fi3g3AM!&s8$gi3h3AM!&sS$h!yL+0!yr9i3i3AM5!sS$i!sSEj3AM!&<D$j!sSEk3AM!&<w$k!z{7!sS1l3AM!#s>$l!sSEm3AM!#s^$m!sSEn3AM!#sZ$n!|x?!#^8$o2_H!sR$oi3p3Cfc!s3$p!t4?!s_%q3_H!t4%qi3r3Ha!#^<$r!tnC!t;%!tgEs2Q!v=%si3t2Q!&x^$t!s^+!wK<u3Q1!sS%u!#3nBi3v2Q!&yQ$v!vuEw3Q2!yN%w!t#Ex3Q3!ww%x!sSEy2Q!sR%y!sREz3Q3!w=%z!sSE{3Q2!uV%{!uVE|3Q2!vW%|!xlE}3A0!#aL$}i3~3Wao!s3$~i404WlbspB2140i413Ww!s3%1i423US8!s3$2i434L10!|i$43i444L!&}g%44!uND454L11!y4$45!sTE64L12!s4$46!sTE74L17!tX%7!vSD483L8!t%%8!t%E93L4!sS%9!sSE:3L!&IR$4:!sSE;3L9!u&%;!sSE<3L8!xW$4<!sSE=4L20!sT%=!sTE>2L!uW%>!vYE?2L!s~%?!s~E@4L2!s4%4@!sTEA3L2!yp%A!sSEB3L5!vY%B!sSEC3L1!sS%C!sSED3L4!uX%D!sSEE3L7!x]%E!sSEF4L16!t%%F!sTEG4L1!~8%4G!sTEH4L18!v\%H!sTEI4L2!ze&I!sTEJ4L2!w`&J!sTEK4L2!|>&K!sTEL4L2!w5&L!sTEM4L2!xe&M!sTEN3L6!u,%N!{>?2!sS$O2G!v/%Oi4P2G1!s2$P!s^+0!s^82i4Q3_H!s_%Qi4R3SST!s3$R!t@?!tm%S3SPB!sS$S!sSET3_H!tb%T!sSCpB013q!sLHo!tGEU3SSS!tG$U!sSEV3RTC!sS$V!w8C!#HxN2!3?D%2!3?D82!3?D`2!3?D'2!3?D/2!3?%$2!3?D5!sA+!#HxQ2!3?Da2!3?DOe!zU'W2A!|C%W!{6?!x1%X2A5!sR$X!sRC!zL20!zL~!zL+Y2A!{l%Y!sREZ2A!#45$Z!sR'1!zJgC!zJ&A!zJ9@!zJX!8v''B!zJ+@!zJ0@!z/%?!zJ6!sA'!zJ;!8v':D!zJbE!zJOSFOeQFOei4[3HHIpB214[i4\3Hfl!s3$\i4]3HKF!s3$]i4^3HIN!x,$^i4_4HOU!#6W$_!{%E`5Hstrm!sU$`!y>Ea3H!#7-%a!sSEb3HHD!sS$b!sSEc3HPV!sS$c!sSEd2HW!sR$d!sREe2H!#7:$e!sREf3Hsp!sS$f!sS?!#;L$g2H!#7f$gi4h4HGR!vd%hi4i2MF!s2$i!tAEj3_H!#3w$j!sSEk3_H!#3x$!#T,D4l3_H!#=i$!#T,C!y>Em3_H3!ss$m!sSC!sL$Q!syEn2Zs!sR$n!sxH!#=b~!#=b/2!t@'mi4o2MP!s2$!#6nEp2M!z#%p!tRG!v@-1!ul~!ulL!u:%q3Hsc!tG$!sy+!#8W:i4r4El!1'5$4ri4s3Eh!s3%s!xjEt3Ew!sS%t!sS=i4u3HS!z4%ui4v3HRZ!s3$v!t/Ew2H!#4V$!#Wp+0!u>;x3Hs!#>>$xi4y3Hsn!s3$yi4z3Hfq!s3$zi4{2H!v9%{i4|3P1!|j%|i4}3P1!tt%}i4~3P!#Tf%~i503P11pB0150i513P19!s3$1i523HRG!s3$2i534HSP!wj$53i543HAF!s3$4i553HDI!s3$5i561!tO$56i571Y!s1$7pB012{i582m!t8%8i594reg!v}$59o").
Qed.

Lemma SPLL_keepL : forall m M, SPLL m ->
  (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v) ->
  SPLL M.
Proof.
  intros m M HS Hk. unfold DSlA6a_1.SPLL in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Hk; [assumption | lia | cbn; lia]).
Qed.

Definition lit_pcL (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : word :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end X then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x7a0)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xe68)) : word).

(** * both: the literal arm, f + 0x5a4 -> the flush (f + 0x7a0) or the tail (f + 0xe68): litA then litB *)
Lemma lit_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> DREGSL regs ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X <= 2 * ws ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next X + 3 <= 3 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0x5a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (lit_pcL X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_3_free.slit1 X) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ FLREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 13; 14; 15; 16; 17; 19; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hs1 Hsn0 Hsn3 Hse Hwb Hfc.
  pose proof HDI as (_ & _ & (_ & _ & Elbs)). pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (litA_blkL regs m1 m X HDI HAF HSPL HRG Hs1 Hsn0 Hsn3 Hwb)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & Hk1 & HR1 & P19 & P11 & P12 & P13 & P14 & Hfr1).
  pose proof (SPLL_keepL m M1 HSPL Hk1) as HSPL1.
  set (c := arr_get (ds_window X) (ds_strstart X - 1)) in *.
  assert (Hc : 0 <= c < 256) by (apply Hwb; lia).
  assert (Ecc : wrap8 c = c) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  destruct (litB_blkL R1 m1 M1 (slitA X) c HDI1 HAF1 HSPL1 HR1 P19 P11 P12 P13 P14 Hc ltac:(apply Hfc; lia)
              ltac:(cbn; lia) ltac:(cbn; lia))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hk2 & HR2 & Hfr2).
  exists R2, M2.
  split; [unfold lit_pcL; replace (ds_sym_next X + 3) with (ds_sym_next (slitA X)) by reflexivity;
          replace (ds_sym_end X) with (ds_sym_end (slitA X)) by reflexivity;
          eapply mstepsF_trans; [exact Hms1 | exact Hms2] |].
  split; [replace (DeflSlow6_3_free.slit1 X) with
            (set_dyn_ltree_fc (slitA X) (arr_set (ds_dyn_ltree_fc (slitA X)) c
                                          (wrap16 (arr_get (ds_dyn_ltree_fc (slitA X)) c + 1))));
          [exact HDI2 | unfold DeflSlow6_3_free.slit1, slitA; cbv zeta; fold c; rewrite !Ecc; reflexivity] |].
  split; [exact HAF2|].
  split; [intros a0 w0 v0 Hc0 Ha1 Ha2; apply Hk2; [apply Hk1; assumption | assumption | assumption] |].
  split; [exact HR2|].
  intros r Hr. rewrite Hfr2 by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
