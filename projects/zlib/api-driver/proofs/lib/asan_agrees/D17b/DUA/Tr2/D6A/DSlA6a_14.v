(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 82dad514c72cb3032c51d0e858ff9d4f *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   match arm's tally counts (f + 0x86c -> f + 0x900: dyn_ltree[_length_code[len] + 257].Freq++, then
   dyn_dtree[d_code(dist - 1)].Freq++ through _dist_code's .got slot        ) and the lookahead / prev_length updates
   before the insert loop (f + 0x900 -> f + 0x95c). Kit: DSlA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DSlA6a_14 () := KReplay.lz_vm "#%dnC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp5TABFL!z[25Logic2eq00C8!zSUPropExec4getrK!|%D!}>>1Z!}7/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3mul!sC=po!s`>sub!w<83and00!s^<2lt!sz=opp!s_>e!w-@1!s`<6moduloC!#4Md6ZIface7arr_getC!#5Gq?ds_dyn_ltree_fc!vG=add!tK{d!tK'!z6X7BitsLib2BR!~Eg6Segs6a8s6a_segs!#83qF!vdt>ds_lit_bufsize!t~rRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!w$x_!x{$!t$r<ds_hash!t'$!#;H9x00I!~#U4LibA5ExecF7mstepsF!#<8amkst!~on7s6a_romC>!|ng!#@'&3FXG4Walk5mB_st!#Fp;3nat00!#5wX6MemRel4cel!#<h<6of_na!tO=4bool!tP[9!#>Y$Tac6reg_inK!t5<list!#@O3!sF31K!tuA2!#9@`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!~0f9TreeM!s0$tree_len!toc9dsl_pendA!za`9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#F?7notK!#RKB2!v2`5cell!xUc8p!#=P%K!#4V?2!sEA1!#G=qlen!uNb6p!#>v$!sldhea!z5[Z!#3=&z!#3=k6p!#?E$!t_a9zsl_inpu!#<<g<DeflBlkApi6a:zsl_outA!#UJh!#F5+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_outC!#5F;length!#F9r:cs_out_!#J>u<cs_avail!#>t]!v<'5zp_in!tps8cs!}ym!y,,5dsh_K!szq9dsh_flush!#b9q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|{&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#AH^!{J'8z!#B8&!#emfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#G}75proj1!x/k9!t>&ok!x5j6uar_o!#F:V3Lib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#nrA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!{Mk7A_SHGOT!svpVAR!#6FkSHB!#nd<div!w#g7TrApi6a6ubt_S8!#AlqUBT_d!#<vY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#KSq8apart_ijI!#{,<0C4!y9&9micromega;ZifyClasses;rew_iff_rev!#922Peano2lt!siB5mkre!#e#34Znat5Nat2Z6inj_lt!#|{72eq01I!t/5:ZM!t:,!sw$!vM$!$/2=!#d@$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#i[A1!sxA=!sx0C!xo<4fin!#]JY:FillWinMem5!}J$!|X,5Lists7ListDef3nth!xe=prod!#mpW!#3x'!#YC%_free:zr_!#MW%K!tAA1!#<yg!#r%&9dc!#Bi$L!vkY7RomRead9rom_clear!#M|YTreesRod5tr_l!#6yg:!sy'6a3R6a!tffhi!skb8tr_sdesc!#Xxr;dist_code_a!$0;~e_dl!$/v~!t-w=ds_bl_!$0|&!t+~!u2u;!t+%count!$+Nyp!#`Dsds_depth!#=s?2!#=UE8!sJF5!#;QH3!#<CD2!sIE3!#T_76eq_i!#;?-!$;{5!s`98!s`%_!#;/+!#Bn'divAZplus_mod_idemp_l!#F^d5_free;mod_pow2_le!#K\;=!sK%s_bou!#<Z[!$AT+6zw_eqm!t=<7mod_mod!xbF7!wpE7!y,I1!#H[75False!$B:=8ltb_spec!#>];8BoolSpec!sl>3ltb!}3s@set!$?D0!t/{l!t/m!#{]-s!$Ctg!sx&6wrap16!$2]<shiftr!t?f!#=y$Tab?!#<x+!|F$!#5[?!#4DE4!{vF3K!#F@96Forall02I!}tX6!}t%8sidecond!$71[!sn'c_deno!#ssY!$6M+3mkE!#w/;3app!t/c6NoVa!$,NZ!sm,2F!$90c3F0'K!x'i5K!#7ib4e!#;n$!sni3!snj1!snj:!snj9!wvj1K!$ck?5Instr;branch_!sX$2!sXT!y&k;!ujj3!sn`6!#SH$01!}+c=symex_read!#AX>9mod_small!$I%^3rdn!#B<c2ed!$<9C1!$jT:?!s<26BvBase=bytes_le_to_Z!#d<g!#j+$Sym6sh0_r!#CsF6!$N/8or!#_Z7!#bh:3!#D>C5Psatz!#I|7!s{;2!s{K6!s{N1!s{K5!sOK!#GUE5C3!#tZ$7tactics<f_equal_hel!#<=Y!$Ba%<cell!|Y%at!$PUy6img_S!$ifiKBase6a8IMG6A!$/Ni!s|3HI!v$z7img_PBL!#M}<div_mod!#O]@neg!#O]%!sM'5!yM$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#MC;:comparison!#ME=7!sL%e!{]K4!{]>3Pol!#8uZ!{>&!#5t%!{?'!#JamA!$>I$!#Jc,!#]Ks!t0/!$t#p9sh_apartS!#K[B1!#Jk_9scs!#Jlh=!t^%_of_rev!#uN73and!#?<d7pins_okI!#BRh0!#>sdvv!uJc8vb_go!#MBe8f!soj7rg!so$I!#Dxf!#RO`7flat_ok!#Qb<s!#_?Z!tv'sok!t/@fst!#~&=9is_nonneg!#6t;>pow_po!sND:pow!sJ'!#6v49SatDivModCZ_mod!sP&!sWJdiv!sW3!#FGH>Riscv!sE+8store_ok!yzc>!#J>$!su'!#Ex2!$&i%!#ax5!$&F3e!$83@;bv_unsigned!$'_A7!$+J%!sMB9and_morph!sOB6eq!su%!#i-6!$,Z$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$-XDa!%$e=6to_na!#8|c8!#3e%!#4VV!$rL,6acc_in!ska<rng_acc_litZ!#E#y3FRf!t%z4FRsd!u,}s!$G%madow_of!t{}!$#@Y7!zV%F7accs!#5/[!sl'8run_accs!#D@o5dslCA!}-c;entry!%?H$!u\a<symexF!$3t%!#<l^9sym!%A&%!#bcj<!#@E`s!vD$!$KEW!sl51I!v;j!#A|`3run!%E$=N00!#<2@5bv_eq!#CO`reg!|m]!vu+_reg!#F^dchang!$x6Z!sn-sr_pi!${JZ!uJ&5sr_i!#FAainv!vyc4s_pc!sh`9mem!#P]^!v-+_log!#g4U7CatExec6wbytes!#f$RZ_to_le_!sc%!#49b6szwrap!$L-qDI_st_fcK!$46rtree_id!$|Pg!%+T+4toff!sxp5tsiz!#:[V!$Pr78sxaddm16!$9&sset!$;4z!wr%!xr~2!$f?q9AF_!}I&!~3]D!#_U%!}\f!#b[%;sub_frang!sobA!so-_later!su`@!su/here!$U]9x!$KMh!#3d+7DI_eqs!%5X`@cell_write_oth!v&[!#<R+:!%=N$_sub!#kW@pos!sG<Bdiv_lt_upper!#k\1!sR3?!$4?$_!sz%w2!}vs6d_code".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DSlA6a_1.
Import DSlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
From Ltac2 Require Ltac2.   (*     (        ): the one-pass keep_arith below (Ltac2 module); Required, not Imported *)
(*     (        , Ltac profile of DSlA6a_15's 140-fuel run, round b7: keep_arith 19.5 percent of the run, 266,500
   is_arithZ calls): keep_arith's filter in ONE pass, in           's form (its A_i2wA d05db7ee). The old
   `repeat match goal` restarted from the newest hypothesis after every clear (quadratic in the context). Newest first,
   each Prop hypothesis that is not Z arithmetic in is_arithZ's sense is cleared unless another one still depends on it;
   a hypothesis depends only on older ones, so this reaches the old loop's fixpoint. Control.once: no backtracking into
   the filter (a later failing lia under first [..] would otherwise retry every keep / clear choice). *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := DSLOW_FRAME6a.
Local Abbreviation FR := DSLOW_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 5088) 5088.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*                                (    , proof only):            's D6A speed fix (                     , relayed by
            from           ): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations (its Ltac
   profile of InitBlk6a: 72 percent of a run sentence was that tactic generalizing every division in the context). The
   11-15 tactic stays as the fallback of the first [..]. This text's side_closer has no division branch of its own (its
   last branch calls div_lia0), so only div_lia0 changes. *)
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
(* r2: HIS's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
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
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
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
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

(*                                (speed, proof only,       the FRMSL / SPLL sentences took 17.2 / 16.8 s u in round
   a03b2): the computed frame-offset step (cell_wo_offS / cell_wo_off0S, no lia) is tried before the two branches that
   prove the address equality with lia, so a store that misses the cell costs no failing lia. Every branch is the
   11-15 one; only their order changed *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSLOW_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSLOW_FR6a, DSLOW_FRAME6a in *.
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
(*                                (speed, proof only,       one dia_top sentence took 2.20 s u in round a03b3): a
   store level whose DI and AF facts are already in the context is not walked again (the first branch below), so the
   walk can be given in two sentences: the lower part of the tower first (wb_down), then the whole. In one call, as in
   11-15, the first branch never fires (each level's facts are made once, on the way up) *)
Local Ltac wb_down n M :=
  lazymatch n with
  | Datatypes.O => M
  | Datatypes.S ?k => lazymatch M with wbytes ?M1 _ _ => wb_down k M1 | _ => M end   (* S is the Section's state *)
  end.
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      first [ lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _, _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            | dia_top_up HDI HAF M M1 a bs ]
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end
with dia_top_up HDI HAF M M1 a bs :=
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DSLOW_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSLOW_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L256 & L240 & L232 & L216 & L208 & L224 & L80 & L8 & L56 & L88 & L104 & L0 & L200
                      & L112 & L64 & L40 & L192 & L136 & L128 & L120 & L160 & L152 & L184 & L176 & L168 & L48
                      & L144 & L72);
  unfold cell in L96, L256, L240, L232, L216, L208, L224, L80, L8, L56, L88, L104, L0, L200, L112, L64, L40, L192,
    L136, L128, L120, L160, L152, L184, L176, L168, L48, L144, L72;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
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


Local Abbreviation FRMSL := (DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (DSlA6a_1.LREGSL S sp).
Local Abbreviation DREGSL := (DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (DSlA6a_1.FNREGSL S sp).
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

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
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DSlA6a_1.SPLL in K;
  destruct K as (K96 & K256 & K240 & K232 & K216 & K208 & K224 & K80 & K8 & K56 & K88 & K104 & K0 & K200
                 & K112 & K64 & K40 & K192 & K136 & K128 & K120 & K160 & K152 & K184 & K176 & K168 & K48
                 & K144 & K72).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DSlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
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
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(** * f + 0x86c -> f + 0x900: dyn_ltree[lc + 257].Freq++ (lc = _length_code[len] in a0 as 4 lc), then
    dyn_dtree[d_code((dist - 1) & 0xffff)].Freq++ through _dist_code's .got slot (dist in a4).
                          at zlib 1.4 the code takes &_dist_code pc-relatively (auipc at        ) and reloads the
    16-bit mask from the frame instead (a re-read of a known cell: the executor takes no read value for it), so the
    1.3.1 read of the .got value        is gone *)
Definition mB_st (Y : deflate_state) (lc D : Z) : deflate_state :=
  let dc := d_code ((D - 1) mod 2 ^ 16) in
  set_dyn_dtree_fc
    (set_dyn_ltree_fc Y (arr_set (ds_dyn_ltree_fc Y) (lc + 257) (wrap16 (arr_get (ds_dyn_ltree_fc Y) (lc + 257) + 1))))
    (arr_set (ds_dyn_dtree_fc Y) dc (wrap16 (arr_get (ds_dyn_dtree_fc Y) dc + 1))).

Lemma mB_blkL : forall regs m1 m Y D lc,
  DI m1 m Y -> AF m -> SPLL m -> TABFL m ->
  getr regs 10 = zw (lc * 2 ^ 2) -> getr regs 14 = zw D -> getr regs 2 = zw SP -> getr regs 23 = zw 2147450880 ->
  - 2 ^ 31 < D < 2 ^ 31 -> 0 <= lc < 29 -> (D - 1) mod 2 ^ 16 < 32768 ->
  0 <= arr_get (ds_dyn_ltree_fc Y) (lc + 257) < 65536 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc Y) i < 65536) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x868)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x8fc)) : word) M s6a_rom)
    /\ DI m1 M (mB_st Y lc D) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ (forall r : reg, reg_in r [10; 13; 14; 16]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_14 ()) [] "#Gq-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1DQ1Dg005lS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Fg008XS1Gf4f3f2O<g00:0S1H!s]:Q1FQ1Gf4O8g00;DS1I!sO%5flush!sI$f5O4g00<VS1Jf6O1g00=iS1K!uR%>CS1Lf9g00?DS1MQ!v\$?gS1N!vJ$!vo$OO1S1Pg00@ES1Qg00@aS1RQ15Q1PO2dO3O2g00ADS1Sg00BHS1Tf4g00BeS1UQ!sp&!w<&VQ1VO2S1WO2S1XO1O3Q!tY$Q1Lf:Q!tO$!sX'1!s%$!s^&YO1S1ZO1S1[Q1QQ!tM&[!tM$S1\O2Q1Sf6!sv1;!sv'V!sY-V!u$&Q!t{$CBS1]!vh&N!y=1!tM%!uw$^O1S1_O1S1`!t\%aO1S1bO1S1cO2S1dO1S1e!tI/<!uA-!s_$f!tQ-f!tQ,!tD4!s%D1!s%I!vN$gO1S1hO1S1iO1!s$5S1jO1S1k!sB7!sH'l!s,%mO1S1nO3g00C_S1og00D:S1pg00DVQ1U!w&$NQ!t;%qO2S1rO1f9O2Q1pf9Q1rO2O2Q!s^$E3S1sg00EOS1tf9O2S1u!sL&N!u1$!xT$vO1S1wO2O2S1xQ!t7$EmS1yQ1]f;!sP$3O1O2!tI-!}|$zO2S1{O2!vvC!~G$|O1S1}O1S1~O1S20O1S21O1S22O1S2!z7%24O1S25!u3$Q1sQ1tg00FMS26!~>%G_S27f=!|e$I?S28!tl&1Q1|!sg%9O2O3S2:!v&$Q2:!ti&!t#%;O1S2<!v;%D!t1+f0O2S2=Q1pf0!st'2Q!x=$2>!s|%?!vo&!sW%Q!t]'I\S2@f@O1f1O3S2A!tC&AQ!t3%!#4^$i201ipB1120f<Q!#4MG!#3n%Af@f?O<!x7%K<S2Bg00L=S2C!w771!s+1!s//!s5+!s8%!w2&DO1S2EO1S2F!zD02G!s,%HO!z^32I!tG:1Q!sT7J!tu=!s/$!t7%!s^5Kg00MQS2L!v==O6S2!vb2Q1Tg00NbS2N!sQ$O1!tM$7O1S2OO2S2PfAf@O;!vm%PAS2Q!wQMBfAg00QRS2Rf@!z=$RlS2S!s2&TDS2T!s2&U\S2Uf@O1O?!yG$K!yA%W4S2Vf@O1Q2V!tm&O3!sG/XNS2W!sG%W!sG-KQ1DQ2N!s?%!uO'O3O2O2O2g00YkS2XQ1>Q1>Q2XQ1B!s%$og00ZES2YQ2Cp,3RNGg00[MS2Zp,2fxfFQ1MQ1<!wf-!y9/2!yK7!sA+OO1S2[O1S2\O1S2]!wz%^!x97!sA%_Q1QO3S2`fDg00\NS2aO5Q!tY'1!tY42!tD7!yG%!t4>b!t4&cf0Q2aO5S2dO4!w#$!}$NEf0g00]aS2efCfAfBO3!}6$Q!#>QB0O8S2f!sP$Dg00_>S2g!s1&]S2hQ2CfGf2f1f0O5Q1sQ1df3O2S2iQ1sQ28f4g00`_S2jf3O1O2!t%$O2S2kQ!sc%6f5f4f3O5!#3Z$!#A@%2l!#3i&11vpB1121i221w!s1$2i231a!s1$3Q16Q15O1S2mQ1Kg00a?S2ng00a_S2o!uk$bfS2pQ2m!#<9&P!vn&qQ!s=0N!wN$DO1S2rO1!sJ$!sG1[!s^&s!s=1z!s=$g00cFS2tQ2m!{+$!s$$S2u!{1$cfS2vO3S2w!#=p+3f1O2S2xQ1LfHf1O2O3!ui'41r!uS$4!{r%O2i251MpB0125O2i261R!s3$6O2f0Q2BQ2CQ2IQ2JQ2KQ!#3C32PfCfB!~|$Q!~wOEfDQ2RfCO1Q2S!s,%T!s,%UfC!~c0Q2V!s?%!~^6Q2W!sB%!~Y7C!~Y7!tvSFfEQ2RfD!tv%!s,$T!s,%UfD!tv4D!tv>D!tv;D!tv5Q!#4J6Q!#4E,!~e+JQ2`fH!}p$Q!}pWIf0Q2efGfEfF!}k'!}G'Q!}B$!|X&K!}=+!|L'!|G%!|B%!|=&2mQ!zD+!z;%L!z;/!z61!z1'!z+/!w`NHfGQ2RfF!w`%!s,$T!s,%UfF!w`4G!w`>G!w`;G!w`6!s{/H!s{>H!s{;H!s{3!x[MNQ2`fL!x[]M!x[%KfIfJ!x[@O!x[YP!x[P!ve+J!ve>K!ve;K!ve4!s]/L!s];L!s]1!wBMRQ2`fP!wB]Q!wB%OfMfN!wB@S!wBYT!wBWWfN!vG;O!vG1g00dFS2y!#8\CQfPf=!#HK&eKS2z!sY/fQ!sR'fPO8!sK%fVS2{Q2C!sB%fP!vz$g00g`S2|fPO1!s5%i7S2}!sM'p!sM,j@S2~!tY+fQ!yW$g00kGS30!sz%g00lKS3!yr&30fQg00mSS32p,1pO1Q2PO3!#Vh$n`S3!u|%A!sw&0O1g00o9S34Q1@O1S35O3O1S36Q!sP'fSf1O1Q!s?%!#<V&71x!wM$7!wM'O!#9w+!v21R!v2+Q!v2$Q!v,%!s=$fQ!z%%2|fQ!v$$Q!u{%R!sV&!sC%!uv-R!u[+!sf$Q!ul-RQ!ug3Q!u;/T!u;4!u65!|>MWQ2`fU!|>]V!|>%TfRfS!|>@X!|>YY!#:7P!wx1T!wx+S!wx/U!wx$T!wx+T!wx/U!sV$T!wx5U!wg+U!wx3U!wxAW!wxG!tl+V!tl$U!tl+U!tl/V!tl$U!tl5V!t[+V!tl3V!tlAX!tlD!ydM[Q2`fY!yd]Z!yd%XfVfW!yd@\!ydY]!ydQ!wV$X!wV$W!wV+X!wV/Y!wV$X!wV5Y!wE+Y!wV3Y!wVA[!wVE!tW%Y!tW/Z!tW$Y!tW5Z!tF+Z!tW3Z!tWA\!tWB!y,M_Q2`f]!y,]^!y,%\fZf[!y,@`!y,Ya!y,Q|f[!wA/]!wA$\!wA5]!w0+]!wA3]!wAA_!wAC!tK+^!tK$]!tK5^!t:+^!tK3^!tKA`!tK@!xdMcQ2`fa!xd]b!xd%`f^f_!xd@d!xdYe!xdQ!w5$`!w5$_!w55a!v|+a!w53a!w5Ac!w5A!t62b!s}+b!t63b!t6Ad!t6>!xCMgQ2`fe!xC]f!xC%dfbfc!xC@h!xCYi!xCQ!vx-d!vg+e!vx3e!vxAg!vx?!sh%f!sy3f!syAh!sy<!wqMkQ2`fi!wq]j!wq%hfffg!wq@l!wqYm!wqP30fh!vc3i!vcAk!vc=!sf%j!sfAl!sf:!wIMoQ2`fm!wI]n!wI%lfjfk!wI@p!wIYq!wISl!vPAo!vP:fV!#[zOofnQ2RfmO1Q2S!s,%T!s,%Ufm!#[z%g00o[S37Q2Cfog010^S38!ti&!#wx%g011fS39g012ES3:!s8$2dS3;!vW$RfnO1O2!#uE$!s5+O7!y3$!s~+46S3<!s~'VQ39!s%$:O1O1S3=Q!sr&S!sr1S!sr95<S3>!sr-!se+T!se1T!se-g016BS3?!sj'7MS3@!sj%!v[&1SQ2U!sX$6!sV%8SS3A!sV$!sH$!sD'4!sD%9\S3B!sA23!sA%;8S3C!wmMpfo!sg'<g01<MS3D!sK$!vk&!u~&!uF&!sQ'5!yx'!#9oPtQ2`fr!|Y]s!|Y%qfofp!|Y@u!|YYv!|YQ!y&$qQ!zq3!ys'!y/'Rfp!zb1p!yn3rQ!z]0!zP-q!zP1q!s`6!zK:!s`0T!s`0?!s`&!zA7q!zA&Q!z<%r!yy+q!z<&Q3B!s<2!#7p$!z2Nsfr!sb'<Q!z,-q!z,%!s,$!u$$!sL'!z,1!us+s!vU<r!vU1r!vU3s!vU<!s`0T!s`0?!s`&!vU7r!vU1s!v?+r!vU-!s<1!vUTtfs!sb'!vU0r!vU%!s,$!u$$!sL'5!}ZWxQ2`fv!}Z]w!}Z%ufsft!}Z@y!}ZYz!}ZVu!y?<t!y?1t!y?3v!y?<u!y?1u!y?3v!y?9u!y?1v!y%+u!y?-!s<1!y?Twfv!sb'!y?0u!y?%!s,$!u$$!sL'5!|l7w!uq<v!uq1v!uq3w!uq9v!uq1w!u[+v!uq-!s<1!uqTxfw!sb'!uq0v!uq%!s,$!u$$!sL'5!|0U|Q2`fz!|0]{!|0%yfwfx!|0@}!|0Y~!|0Vy!x[<x!x[1x!x[3z!x[9y!x[1z!xE+y!x[-!s<1!x[T{fz!sb'!x[0y!x[%!s,$T!s,%!sL%5!{L0!u5${!u59z!u51{!tw+z!u5-!s<1!u5T|f{!sb'!u50z!u5%!s,$T!s,%!sL%5!zhRp+01AQ2`f~!zk\p+01@!zn%}f{f|!zn?p+01B!zqXp+01C!ztQ!x'$}!x'9|!x'1~!wm+}!x'-!s<1!x'S!v6%~!se'!x-0}!x-%!s,$T!s,%!sL%5!z;-A!vO&@!tU+~!tk,!s?5!tnWA!sm$!sh'!tq0~!tq%!s,$T!s,%!sL%5!ywTEQ2`!x-$!yz`D!yz$!yX$!us%+01A!z'CF!z'\G!z'Q!ws'B!wZ'!tm%!wv0C!sB/B!wyZD!vh&!sk+!w|/!s:&Q2S!s0+T!s0+!sX+5!yy+!te$D!te/C!teZE!sp$!sk-!te3C!te+C!te+C!te+C!te%!ymPI!ym&G!ym`H!ym+Fp!v}'E!ymCJ!ym\K!ymQ!wg$F!wg/E!wgZH!vI&!sk$F!wg6F!wg+F!wg+F!wg+F!wg&!tGUI!tL$!sm&G!tG6G!tG+G!tG+G!tG+GO1O5!y-PM!y-&K!y-`L!y-+Jp!v]'I!y-CN!y-\O!y-Q!wIQK!u=$!vo&I!wI$1og01=_S3!}o$KO1Q1o!sz&!s6+Q2~g01?6S3F!t1@!t#&JO1O8!vY$!si%!#f=%!wQ%!$^0'FO2S3GQ1F!#b53p+01M!#p4@!yO1K!yO+K!yO+K!yO+K!yOTQ!yO&O!yO`P!yO+N!v'+M!yOCR!yO\S!yOM!sJ%f0Q!xc%M!xc2N!xc'Q!x^IM!x^'O!sd%!x^-NQ!xQ=P!#u_B!t`,O!t`RN!t`'P!sd%!t`-O!t`>Q!#r7>!z11O!z1+O!z1+O!z1+O!z1TU!z1&S!z1`T!z1+R!ut+Q!z1CV!z1\W!z1U!xB,Q!xBRQ!xB'!w<$R!xB/R!xB>T!#wSA!tNLR!tN'!xZ$S!tN/S!tN>U!#tC<!yh1S!yh+S!yh+S!yh+S!yhTY!yh&W!yh`X!yh+V!ur+U!yhCZ!yh\[!#4sU!x0LT!x0'V!u<&!x0,V!x0>X!#yMA!w'%!sf=Y!#yM:!xn1W!xn+W!xn+W!xn+W!xnT]!xn&[!xn`\!xn+Z!v&$!uG$!xnC^!xn\_!#:cV!wH$Y!wH>\!wHIZ!wH+Z!wH+Z!wH+ZO1O5g01@H!v_C!${F'ra!vl/,2HH!vV%1!$pH$F!sD$O2Q1!w<'!$sV'iO1S3HO2S3IO2S3JO2S3K!sa-tp,1SO2S3L!$d`$p,!$wu5!$oZ'!$y/$3M!$gI/3NO2S3OQ!t0%PO2S3Q!t0'pQ1t!#tZ'!to$Q28!#tk,TQ1V!$U2,2S3RO2!sp$O2S3S!tw/!#jm'!sm,!#j~&!s[0T!s[1>!s[3>!tJ1W!tJ-U!sm-V!sm12!sm3!$$\,2S3W!s^+X!s^1@!s^3!s7&!w&1ZO1S3YO1S3!s0$[O1S3\!t[-]!s{/g01AcS3^!y@$!t%/!s8'Q28Q2jg01BiS3_Q1Dg01CIQ2U!ua'!uc$`O1S3ag01Dd!sA/S3bO2S3cO2S3d!tO+e!tL/FAS3f!tL-p!tL$!s8'!#fD$g01GF!tA3gO2S3h!s{+iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3p!#5r%KQ3p!#4cOb!#4c%`!#4c_a!#4c'_p+01]p+01^!#4cBc!#4c[d!#NqP!v3$1oQ3QQ3o!v<Pf!v<&d!v<`e!v<+c!vK$!w>$!v<Cg!v<\h!v<Q!v3$1oQ3SQ3n!v<Pj!v<&h!v<`i!v<+g!vK$!w>$!v<Ck!v<\l!v<Q!v3$1oQ3TQ3m!v<Pn!v<&l!v<`m!v<+k!vK$!w>$!v<Co!v<[20!v<Q!v3$1oQ3VQ3l!v<O22!v<%20!v<_21!v<+o!vK$!w>$!v<B23!v<\4!v<Q!v3$1oQ3XQ3k!v<P6!v<&4!v<`5!v<'23!vK$!w>$!v<C7!v<\8!v<Q!v3$1oQ3]Q3j!v<P:!v<&8!v<`9!v<+7!vK$!w>$!v<C;!v<\<!v<Q!v3$1oQ3eQ3i!v<P>!v<&<!v<`=!v<+;!vK$!w>$!v<C?!v<\@!v<QeQ3ig01H_p!#J8csQ1tQ1G!#DL$1GQ1FO2O2g01J3!t'i!sN'O2S3qQ1!s^+Q1N!%D_$3rO2S3s!tC$KK!tC]A!tC'g01LaS3tQ3G!#LZ71!%E<$3uO1S3vO2S3wO2S3x!tP$N4!tPU!%<B9!s%,7O1S3yO1S3zO1S3{O!%5U23|!u;,S3}!#jC$OPS3~!#i6'3|O2S40!s-&1!|'$~p,1Sg01PaS42O2S4!#V`$~!#MP+3RO2S44!s='!#Lx-S45!s='!#LZ&3UO2S46!s='!#L&/47!s='!#Ka%g01QeS48O2S49!s?$!#Jw'3cO2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AQ1oQ41Q4@!~BPF!~B&D!~BW!w2%+02E!~B+!}t$Ap+02!%9$E!sf$f0O8S4B!~f9G!~f\H!~fP!vW%1oQ43Q4?!v`PJ!v`&H!v``I!v`+!vo%!wb$!v`'!v<;K!v<\!%1{P!v3%1oQ44Q4>!v<PN!v<&L!v<`M!v<+K!vK$!w>$!v<CO!v<\!%/\P!v3%1oQ45Q4=!v<PR!v<&P!v<`Q!v<+O!vK$!w>$!v<CS!v<\!%-VP!v3%1oQ46Q4<!v<PV!v<&T!v<`U!v<+S!vK$!w>$!v<CW!v<\X!v<Q!v3$1oQ47Q4;!v<PZ!v<&X!v<`Y!v<+W!vK$!w>$!v<C[!v<\\!v<Q!v3$1oQ49Q4:!v<P^!v<&\!v<`]!v<+[!vK$!w>$!v<C_!v<\`!v<Q9Q4:!xp%!#<QA!uA$!%7C%1RmS4!tv$^O!%7-$1TDS4D!u3&!$y8$42!vM%!s=,!#A>/!sB4<!sB>!#AH,!sB4!#AM,!sB4!#f5&48!x%&D!s%$s!#AS+f1O2S4E!#ec$f2!s5%FQ3dO2S4G!#j%$f2O2S4Hg01UQS4I!t,&cf4f3O4!w/%S4J!w8+000i284len'!wF$8i292P!s2%9!vL%V]S4K!tu+!$/:'GO2S4LQ1]!w9%O2S4M!u/$g01WmS4N!w9,!uA-f!uA0OQ1sQ4FQ3hO2S4PQ!tg1!t_%!tY/YIS4Q!we53!vi$Q!w&5!s?1!#E:-3!#mO&gO2S4R!sK&_!#h2-g!zW'!zQ'!s$5!}XPc!}X&a!}X`b!}X+!ss$^!u,$!}XCd!}X\!%#/P!|v%`!xc%!{B+a!|q9a!|q>a!|q>a!|q>a!|q>a!|q;4EQ4GQ4HQ!|=+f!|=1S!zT>Q!|&+aQ4LQ!{j&Q!{e%a!{e/4OQ4PQ!ssBQ!v853!s?0!{D9a!{D3!{9+b!{9S!vQ/b!x$9b!x$>b!x$>b!x$>b!x$>b!x$Mg!x$1T!x$Hb!x$5b!x$6T!x$Eb!x$;b!x$;b!x$<c!x$P!#49Og!#49%e!#49_f!#49'd!u@$!u'$!#49Bh!#49[!%-}P!yS+d!{&9e!{&>e!{&>e!{&>e!{&>e!{&Mj!{&1U!{&He!{&5e!{&6U!{&Ee!{&;e!{&;e!{&<f!{&Q!vO/f!wg>f!wg>f!wg>f!wg>f!wgMk!wg1V!wgHf!wg5f!wg6V!wgEf!wg;f!wg;f!wg<g!wgN!#3iOk!#3i%i!#3i_j!#3i'h!u>$!u%$!#3iBl!#3i[m!#3iXh!zi>i!zi>i!zi>i!zi>i!ziMn!zi1W!ziHi!zi5i!zi6W!ziEi!zi;i!zi;i!zi<j!ziO!vM/j!wI>j!wI>j!wI>j!wIMo!wI1X!wIHj!wI5j!wI6X!wIEj!wI;j!wI;j!wI<k!wIL!#32Oo!#32%m!#32_n!#32'l!u<$!u#$!#32A30!#32Z31!#32Xl!zK>m!zK>m!zK>m!zKL32!zK1Y!zKHm!zK5m!zK6Y!zKEm!zK;m!zK;m!zK<n!zKM!vK/n!w'>n!w'>n!w'M3!w'1Z!w'Hn!w'5n!w'6Z!w'En!w';n!w';n!w'<o!w'J!~NO33!~N%31!~N_32!~N'30!u:$!t}$!~NC4!~N\5!~NX30!z,=31!z,=31!z,M6!z,1[!z,G31!z,431!z,6[!z,D31!z,:!uU2!s?1!z,932!z,K!vI/2!ve>2!veM7!ve1\!veH2!ve52!ve6\!veE2!ve;2!ve;2!ve<3!veH!}jP7!}j&5!}j`6!}j+4!u8$!t{$!}jC8!}j\9!}jY4!yg>5!ygM:!yg1]!ygH5!yg55!yg6]!ygE5!yg;5!yg;5!yg<6!ygI!vG/6!vGM;!vG1^!vGH6!vG56!vG6^!vGE6!vG;6!vG;6!vG<7!vGF!}-P;!}-&9!}-`:!}-+8!u6$!ty$!}-C<!}-\=!}-Y8!yIM>!yI1_!yIH9!yI59!yI6_!yIE9!yI;9!yI;9!yI<:!yIFg01Z]!#3]&g01\7S4`g01\R!s;'!}4$g01]d!s83_2!s_-`7Q2pg01aMS4ag01bQg01cUQ1<g01d;O2O1Q2tQ4aO1O3!vG$g01eH!sw%1g01fa!s2&!tg%fIO3!u]%!yM+:g01h9S4b!%aG&!s%/=O1S4cO1S4dO1S4eO1S4fO1S4gO1S4hg01iIS4iO5!sv-Q4iQ!sA$jYS4j!%0`&!sF+;Q4bQ4hQ!s\1;!s\%Q4jO!$mbO3@!}#&>!}#`?!}#+=!t\$p+03<!}#CA!}#\B!}#P!t?+=!vY8>!vY-p!zy$!&h|5!u[$!v9%!s_+@Q28Q1d!$El/2rO1S4kO1O1S4lO1O2S4mQ4h!$Hj'5!si<}O1S4nO2S4oQ4h!$lh-|O1S4pO2S4q!sf>!tQ+>O1S4!tV$!$ff&4t!sx2!$Gh,3yO1S4uO1S4vO1S4w!u2%xO2S4y!t=F1v!$H+'2S4z!t78!$Hj$8O1S4{O1S4|!sW,}!t1G1!vv&~!t9-50!t914sO1S5!s@$2!sz@!w]$!sN$3!sh-3\O2S54!s`@3[!s`'5!vn;^O1S56!va$57O1S58O2S59!s}=2]O1S5:O2S5;!wk=2EO1S5<O1S5=O1S5!&eD$5?O2S5@!u&>8O1S5AO2S5B!t':!&cY+S5CO2S5D!su=3ZO1S5EO2S5F!tz;!&\y&!$N9+S5!&cD%S5HO2S5I!t/=5>O1S5JO2S5KQ4!$Qo$jO1S5L!sZ:!w|%M!vW=11Q1a!yL+!x+&N!tP;tO2S5O!tH'YO1S5P!sR:!vK%Q!tH%g01keS5R!{`7!x|%!tI'S!$R|0!&h/$5TO2S5UO2S5VQ1mO2S5W!tE;!sl$X!|t:4kO1S5Y!w5'ZO2S5[!y5>;O1S5!va$]!va:3zO1S5^!sv%_O1S5`O2S5a!{7>\!u`%b!ve'1!s%Rj!wu0!s$8S5c!v>;!{y$dQ4hp,1S!sK:4xO2S5e!ui-!z2%f!#4:E4{O1S5g!tX&2S5h!#5H=b!u'-2S5i!t^;pO2S5j!{+>!so2k!tw@!&h8%5lO2S5m!}_>OO1S5nO1S5o!vv'!tX$!#9\:!xj%rQ4hQ5S!tQ>aO1S5sO2S5!#9n-!t^%u!u1@57!tU%vO2S5w!sc/!s8$x!tg;!u,$y!wP:2[!s{%z!v]'{!#40==!sI%|!tJ/:O2S5!#:G:!#80$~!tJ:5n!w~-60!#?^-!tD-4w!sF%1!tD/sO2S62!%td0!s$M!#D3O!%Yt%3C!#D3_!%Yt'3B!uV$p+03A!#D3B!%Yt[3G!#D3XBQ!#Bo>CQ!#B\$!#BH3CQ!#A{$!#AJ3CQ!#A'$!#@X3CQ!#@1$!#?u3CQ!#?`$!#?T3CQ!#??$!#>n3CQ!#>[$!#>&3CQ!#=o$!#=L3CQ!#=9$!#<\3CQ!#<I$!#<A3CQ!#<6$!#;d3CQ!#;Y$!#;Q3CQ!#;F$!#:K3CQ!#:@$!#9r3CQ!#9_$!#963CQ!#8~$!#7~3CQ!#7s:CQ!#7h$!#7\3CQ!#7:$!#6m3CQ!#6b$!#6=3CQ!#5}$!#5O3CQ!#5D9CQ!#51$!#4}3CQ!#4e$!#4Y3CQ!#4N$!#4'3CQ!#3s$5!yV6~Q4hQ!#3<0CQ!#3+$!~x^!t3/D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V<D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V;D!{V8D!{Vb!#;NO!%gU%3G!#;N_!%gU'3F!u8$p+03E!#;NB!%gU[3K!#;NXF!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X<G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X;G!~X8G!~Xc!t1/H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;<H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;;H!{;8H!{;`!#:kO!%u:%3K!#:k_!%u:'3J!u6$p+03I!#:kB!%u:[3O!#:kXJ!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=<K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=;K!~=8K!~=a!t//L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx<L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx;L!zx8L!zx^!#:5O!&%x%3O!#:5_!&%x'3N!u4$p+03M!#:5B!&%x[3S!#:5XN!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z<O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z;O!}z8O!}z_!t,/P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z]<P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z];P!z]8P!z]\!#9WO!&5F%3S!#9W_!&5F'3R!u2$p+03Q!#9WB!&5F[3W!#9WXR!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_<S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_;S!}_8S!}_]!t'/T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB<T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB;T!zB8T!zBZ!#8yO!&@W%3W!#8y_!&@W'3V!u0$p+03U!#8yB!&@W[3[!#8yXV!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D<W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D;W!}D8W!}D[!t%/X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#<X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#;X!z#8X!z#X!#8CO!&L+%3[!#8C_!&L+'3Z!u-$p+03Y!#8CB!&L+[3_!#8CXZ!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%<[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%;[!}%8[!}%Y!t#/\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd<\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd;\!yd8\!ydV!#7eOa!#7e%_!#7e_`!#7e'^!u+$p+03]!#7eBb!#7e[c!#7eX^!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f<_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f;_!|f8_!|fW!s}/`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI<`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI;`!yI8`!yIT!#7/Oe!#7/%c!#7/_d!#7/'b!u&$p+03a!#7/Bf!#7/[g!#7/Xb!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K<c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K;c!|K8c!|KU!s{/d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-<d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-;d!y-8d!y-R!#6QOi!#6Q%g!#6Q_h!#6Q'f!u$$p+03e!#6QBj!#6Q[k!#6QXf!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0<g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|0;g!|08g!|0S!sy/h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk<h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk;h!xk8h!xkP!#5sOm!#5s%k!#5s_l!#5s'j!t~$p+03i!#5sBn!#5s[o!#5sXj!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m<k!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m;k!{m8k!{mQ!sw/l!xP;l!xP;l!xP;l!xP;l!xP;l!xP;l!xP<l!xP;l!xP;l!xP;l!xP;l!xP;l!xP;l!xP;l!xP;l!xP;l!xP8l!xPN!#5=N41!#5=%o!#5=^40!#5='n!t|$p+03m!#5=A42!#5=Z43!#5=Xn!{R;o!{R;o!{R;o!{R;o!{R;o!{R;o!{R<o!{R;o!{R;o!{R;o!{R;o!{R;o!{R;o!{R;o!{R;o!{R;o!{R8o!{RO!su-40!x5:40!x5:40!x5:40!x5:40!x5:40!x5;40!x5:40!x5:40!x5:40!x5:40!x5:40!x5:40!x5:40!x5:40!x5:40!x5740!x5L!#4_O5!#4_$43!#4__4!#4_&42!tz$p+041!#4_B6!#4_[7!#4_W42!{7;3!{7;3!{7;3!{7;3!{7;3!{7<3!{7;3!{7;3!{7;3!{7;3!{7;3!{7;3!{7;3!{7;3!{7;3!{783!{7M!ss/4!wr;4!wr;4!wr;4!wr;4!wr<4!wr;4!wr;4!wr;4!wr;4!wr;4!wr;4!wr;4!wr;4!wr;4!wr84!wrJ!#4%O9!#4%%7!#4%_8!#4%'6!tx$p+045!#4%B:!#4%[;!#4%X6!zt;7!zt;7!zt;7!zt;7!zt<7!zt;7!zt;7!zt;7!zt;7!zt;7!zt;7!zt;7!zt;7!zt;7!zt87!ztK!sq/8!wW;8!wW;8!wW;8!wW<8!wW;8!wW;8!wW;8!wW;8!wW;8!wW;8!wW;8!wW;8!wW;8!wW88!wWH!#3KO=!#3K%;!#3K_<!#3K':!tv$p+049!#3KB>!#3K[?!#3KX:!zY;;!zY;;!zY;;!zY<;!zY;;!zY;;!zY;;!zY;;!zY;;!zY;;!zY;;!zY;;!zY;;!zY8;!zYI!so/<!w<;<!w<;<!w<<<!w<;<!w<;<!w<;<!w<;<!w<;<!w<;<!w<;<!w<;<!w<;<!w<8<!w<F!~mPA!~m&?!~m`@!~m+>!tt$p+04=!~mC!+JU[4C!~mY>!z>;?!z>;?!z><?!z>;?!z>;?!z>;?!z>;?!z>;?!z>;?!z>;?!z>;?!z>;?!z>8?!z>G!sm/@!vy;@!vy<@!vy;@!vy;@!vy;@!vy;@!vy;@!vy;@!vy;@!vy;@!vy;@!vy8@!vyD!~7P!%sk%4!%sk_4!%sk'4B!tr$p+04!%skB4!%sk[4!%skX4B!y{;!%o6;4!%o6:4!%o6:4!%o6:4!%o6:4!%o6:4!%o6:4!%o6:4!%o6:4!%o6:4!%o674!%o6D!sk0!%j>;4!%j>:4!%j>:4!%j>:4!%j>:4!%j>:4!%j>:4!%j>:4!%j>:4!%j>:4!%j>74!%j>B!}YP!%iv%4!%iv_4!%iv'4F!tp$p+04!%ivB4!%iv[4!%ivX4F!y`<!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF:4!%eF74!%eFB!si0!%`M:4!%`M:4!%`M:4!%`M:4!%`M:4!%`M:4!%`M:4!%`M:4!%`M:4!%`M74!%`M@!|zP!%`,%4!%`,_4!%`,'4J!tn$p+04!%`,B4!%`,[4!%`,X4J!yD;!%[T:4!%[T:4!%[T:4!%[T:4!%[T:4!%[T:4!%[T:4!%[T:4!%[T74!%[T@!sg0!%V[:4!%V[:4!%V[:4!%V[:4!%V[:4!%V[:4!%V[:4!%V[:4!%V[74!%V[>!|CP!%V;%4!%V;_4!%V;'4N!tl$p+04!%V;B4!%V;[4!%V;X4N!y%;!%Qb:4!%Qb:4!%Qb:4!%Qb:4!%Qb:4!%Qb:4!%Qb:4!%Qb74!%Qb>!se0!%Li:4!%Li:4!%Li:4!%Li:4!%Li:4!%Li:4!%Li:4!%Li74!%Li<!{eP!%LI%4!%LI_4!%LI'4R!tj$p+04!%LIB4!%LI[4!%LIX4R!xf;!%Gp:4!%Gp:4!%Gp:4!%Gp:4!%Gp:4!%Gp:4!%Gp74!%Gp<!sc0!%Bw:4!%Bw:4!%Bw:4!%Bw:4!%Bw:4!%Bw:4!%Bw74!%Bw:!{/P!%BW%4!%BW_4!%BW'4V!th$p+04!%BWB4!%BW[4!%BWX4V!xK;!%=~:4!%=~:4!%=~:4!%=~:4!%=~:4!%=~74!%=~:!sa0!%9,:4!%9,:4!%9,:4!%9,:4!%9,:4!%9,74!%9,8!zQP!%8e%4!%8e_4!%8e'4Z!tf$p+04!%8eB4!%8e[4!%8eX4Z!x0;!%44:4!%44:4!%44:4!%44:4!%4474!%448!s_0!%/;:4!%/;:4!%/;:4!%/;:4!%/;74!%/;6!ysP!%-s%4!%-s_4!%-s'4^!td$p+04!%-sB4!%-s[4!%-sX4^!wm;!%&B:4!%&B:4!%&B:4!%&B74!%&B6!s]0!$}I:4!$}I:4!$}I:4!$}I74!$}I4!y=P!$}%%4!$}%_4!$}%'4b!tb$p+04!$}%B4!$}%[4!$}%X4b!wR;!$xP:4!$xP:4!$xP74!$xP4!s[0!$sW:4!$sW:4!$sW74!$sW2!x_P!$s7%4!$s7_4!$s7'4f!t`$p+04!$s7B4!$s7[4!$s7X4f!w7;!$n^:4!$n^74!$n^2!sY0!$ie:4!$ie74!$ie0!x%P!$iE%4!$iE_4!$iE'4j!t^$p+04!$iEB4!$iE[4!$iEX4j!vt;!$dl74!$dl0!sW0!$_s74!$_s-!wKO5!$_S%4!$_S_5!$_S'4n!t\$!xM$!wKB5!$_S[5!$_SX4n!vY8!$Zz-g01lB!ud'g01mU!u}C!+R@3!v2%!+U/$O!+{-$DQ1yp,1SQ5AO2S63Q1tO3g01ni!sk&3HWF!xU%1sQ1NQ1~O1S64!+wl-Q1s!s5,Q2!}n$g0208!si;3O!-J'-!+sY$!-gT+{O2S65!si$!t|$!si5tQ3b!s]%3b!'%i,:O1S66O2S67O2S68!si$2!vE_Q3:!,p8'1Qg023lS69g024HS6:g0253S6;!sL-!td%1t!u]'O2S6<g025KS6=!y{&6;Q2jQ1pg0260S6>Q3:Q1tg026RS6?!wY$tO2S6@!tI,!vR&!sD&!t%,AO<Q2!sa$lS6BO1g027XS6CQ!s3&88S6DQ1D!s3%VS6E!s3'94S6Fg029XS6G!s;':CS6Hg02:bS6IQ6Ig02;BS6Jg02;bS6KQ1Dg02<MS6L!tu,Mg02=0S6NQ!s<&!tm,OO4g02=WS6PO7g02>7Q!t;&Q6JO2S6Qg02>Yf0f2Q6?Q2ng02?KS6RO2S6SQ1K!s9&kf0f2O2Q6RO3dg02@W!tM%f1O3O4S6Ti2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q6<f0i2=7__arith!s<$=O4i2>7liafas!sO%>Q1QQ69Q6:Q6;!,v1+9Q4hO1S6U!x\&!wd&1N!';5$6VO2S6WQ!x_4Q6>!xA5AQ6UQ6V!xJ&6VO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q6F!vg,HQ!wr$Q6JQ!wh$Q6OQ!wS+!sv$4Q6PO7Q6QQ6T!v@%!v4%!v''Wf0!ux'!um%O@g02A6g02B=S6Xg02BYS6Y!w;$DO2S6ZQ3:g02C9Q3|!|a%2sp!|f1O6S6[g02DLS6\!s`%!{~$tO4S6]O4Q6XQ6Z!v-+6[Q6]O4O2Q3}Q!+\>Y5!'OF%5!'OF_5!'OF'58p+056p+05!'OFB5!'OF[5!'OFQ!+[r[5?!v<&=!v<`>!v<+<!vK$!w>$!v<C@!v<\A!v<Q!+[r[5C!v<&A!v<`B!v<+@!vK$!w>$!v<CD!v<\E!v<Q!+[r[5G!v<&E!v<`F!v<+D!vK$!w>$!v<CH!v<\I!v<Q!+[r[5K!v<&I!v<`J!v<+H!vK$!w>$!v<CL!v<\M!v<Q!+[r[5O!v<&M!v<`N!v<+!u4$J!w>$!v<CP!v<\Q!v<Q!+[r[5S!v<&Q!v<`R!v<+P!vK$!w>$!v<CT!v<\U!v<Q!+[r%5KQ1!w~$RO!+QK/5!'Ei42!'Dz02Q5_!'E{,!s$-S6^Q4nO4!ssH!/6K34uO1S6!t%&S6`!t+5a!s,%bQ64O4!xGPX!xG&V!xG`W!xG+U!uS$!w~$!xGCY!xG\Z!xGQ!w:'UQ!wM4VQ!vS&p!#?a$Q!umPX!ur$!,M6$5VO!,M6%!s0%T!s0+U!s0&!-}3$37!tI&X!'gw+1!-@=9!t,$O!-+d,!s8,!-5q,!ss&!-6V8!si4S!si>!--78!si4T!si3?!si,!'l<%!vQ&1S!uu&W!-#//!sR$!sI$!sE-!z6$3B!sB83!sB$C!wcPY!t`%!sk,!,p_15!,VQ'5!,VQ'5!,VQ'!sX$!$#C[5!#wp%5!#wp_5!#wp'5Zp!z,'!#wpB5!#wp[5!#wpP!yO+Z!{/IY!{/4Y!zD6[!{/?Z!{/4Z!si9!{/=Z!{/4Z!{/6[!{/<Z!{/4[!zk/Z!{/1!sB4!{/W\!t`%!sk,!{/3!,Z8'5!,Z8'5!,Z8'!sX$!$&#3!vK+\!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`%!sk,!w63[!w6+[!w6+[!w6+[O1!$+/Z5!#}:%5!#}:_5!#}:'5^p!yV'!#}:B5!#}:[5c!#3=X^!z8?]!z84]!z86_!z8?^!z84^!z86_!z8<^!z84_!yt/^!z81!sB4!z8W!xj'!sk+!z83^!z8+^!z8+^!z8+^O!-J_8!t%$!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`%!sk,!vI3_!vI+_!vI+_!vI+_O1!$/mX5!$%V%5!$%V_5!$%V'5bp!xg'!$%VB5!$%V[5g!}YYb!yK?a!yK4a!yK6c!yK<b!yK4c!y//b!yK1!sB4!yKWd!t`%!sk,!yK3b!yK+b!yK+b!yK+bO!-L#6!t#$!u\<c!u\4d!u@/c!u\1!sB4!u\W!ym$d!sk-!u\3c!u\+c!u\+c!u\+cO!-LNW5!$+v%5!$+v_5!$+v'5fp!wx'!$+vB5!$+v[5!$+vP!x^+f!x^<e!x^4g!xB/f!x^1!sB4!x^Wh!w<&!sk+!x^3f!x^+f!x^+f!x^+fO!-L~75h!tj/g!u-1!sB4!u-Wi!sp$!sk-!u-3g!u-+g!u-+g!u-+gO!-M;U5!$/Y%5!$/Y_5!$/Y'5jp!wH'!$/YB5!$/Y[5!$/YP!x0+j!wl/i!x01k!sB/j!x0Zl!vh&!sk+!x03j!x0+j!x0+j!x0+jO!-M;25l!te/k!teZm!sp$!sk-!te3k!te+k!te+k!te+kO!-M;S6!$1{%5!$1{_6!$1{'5np!v}'!$1{B6!$1{[6!$1{P!wg%n!wg/m!wgY60!vI&!sk$n!wg6n!wg+n!wg+n!wg+!-{>%!tGV1!tL$!sm&o!tG6o!tG+o!tG+o!tG+o!-3,R6!%bw%6!%bw_6!%bw'62!v]'6!%bwB6!%bw[6!%bwP!wIR3!u=$!vo%61!-M;%!-GQ$63O1!-Eo-!s6&!-9y@!t#$!su&2!-9y%64!sd%!zZ%!vM$3Q!,bl$!-4o565!-L|M!tb$!y8$!s0%T!s0+U!s0&!y8R!%\-%6!%\-_6!%\-'66!uv+!%\-B6!%\-[6!%\-M!sJ%f!-L|%65!xQ26!xQR5!xQ'7!sd%!xQ-6!xQ>8!xQO6!xQ+6!xQ+6!xQ+6!-:H$2Dl!t#$Q4`g02FCS6c!s6$g02GKg02HPS6dO1g02IcQ6dO1O3Q!sI,JhS6e!s=$Q28Q!s1'5JO2O3f2O3O2!#ND'68Q6b!#e0364!#N9$g02L0S6fO2S6gO7Q!/bK2!0$e;3|O6S6h!yv1Q2Pp+069!tE$p+05e!yX%!/Zh0!sI%!s~'+068!/Zn,!sC,!s?$!{3$2|!s3%!xY%}!sL-p!sL/~Q!t^++069!xJ/!sx$!/?S,!s:$!+Y/2!xd4;!xd@!s$'!uW9:!uW/9!uW2:!uW'9!uW/9!uW2:!se,!uW7:!uC/:!uW6:!uWD<!uWF!#4<O!$6<%6!$6<_6!$6<'6<!uR%+06!$6<B6!$6<[6!$6<P!xY5<!xY/;!xY2=!xY'<!xY/<!xY2=!se'<!xY8=!xE/=!xY6=!xYD?!xYG!u//>!u/'=!u//=!u/2>!u/'=!u/8>!ts/>!u/6>!u/D@!u/D!z`P!$:`%6!$:`_6!$:`'6@!uP%+06!$:`B6!$:`[6!$:`P!x1+@!x1'?!x1/@!x12A!x1'@!x18A!wu/A!x16A!x1DC!x1Df1!u+,B!u+'A!#Q#%!#:g&CQ5[Q2OQ3=Q1N!$-f/!+]d'1O1S6i!#b4&7!su$!#lg46C!+JF11Q!+T`&O2S6j!t3&!so'g02MLS6k!st=5I!sY&2?!tJ'@!tJN!+Z;&6lO2S6m!sr2g02NlS6n!swK!$1s0!+Pf&O1S6o!uZ,p!vg,3{O1S6q!t;+PLS6r!u4M!s|/s!vX'!st,QjS6t!u1N!s%$!-Rk/2S6u!#gf%1z!s~+SHS6v!s~S!t+&u!t+-!t0&wQ2OQ4d!xb/TdS6x!t0/!w8Kz!t,5y!#B_4!t7,V<S6z!t7-!#79-!#54QH!#54%F!#54_G!#54'E!ue$p+06D!#54BI!#54[J!#mtW6E!~m,!~Q2D!y%6FQ!~64Q!~1%E!sT8!~1;!sT9!}k4Q!}f%!sT:p!|62Q!}#%!sT:!|d3Q!|_%!sT:!|:3Q!|5%!sT:!{^3Q!{Y%E!{Y3FQ!{&>Q!z}%E!z}8!t?/G!wK<F!tm6G!wK<!sT9!wK;!sT:!wK:!sT:!wK:!sT:!wK:!sT:!wK:F!wK3G!wKFF!wK5!#3HOL!#3H%J!#3H_K!#3H'I!u/$p+06H!#3HBM!#3H[N!#3HXI!zM<H!wo6J!zM<I!sT8!zM;!sT:!zM:!sT:!zM:!sT:!zM:!sT:!zM:I!zM3J!zMFI!zM6!t=/K!vs<J!tk6K!vs<!sT:!vs:!sT:!vs:!sT:!vs:!sT:!vs:J!vs3K!vsFJ!vs3!~@PP!~@&N!~@`O!~@+M!u,$p+06L!~@CQ!~@\R!~@YM!yu<L!wm6N!yu<M!sT9!yu:!sT:!yu:!sT:!yu:!sT:!yu:M!yu3N!yuFM!yu3f9Q28!vS$Q29O2S6{!$rQ%1D!$q;2g02WUS6|Q1Df1O2S6}Q!$vM+X3S6~!$qJ6g02XWS70!$qf8!$q}?Mg02Y;S71g02YbS7!0id$3O2S73!$r2%S74!skA73!$rj+1wO2S75!sa+6O7S77Q34Q6IO1Q!trYQ!tm$ZES78!t>'!t;$!vl$79O3S7:!$t/'!tx@:!$td,i!$td'O7O8!$th:i2?4__x1!|,$?S7;!u\$oQ!0ls'!ug$<!$~v-28f1!tj&=!$wd$7=!t=%2!}7-?S7>f0!yk$p+06DO2!$uv$i2@;!$xn%_de!$yR$@O2!~d,OQ28Q5[Q1TQ2OQ6{O2O2!}&$!}U%7!sy$O1Q6{O3O5g02ZhS7!$}k$yQ28Q1yQ1y!{3%!%$e$5\O2S7@O2S7A!%%P$7Bg02[DS7C!$|U%!s=$!si$KQ1Df0!sk$]!t\%1!$|z'7D!se&EO3i2A1z!vS$AS7Fg02[bS7G!tT%!tK&!sQ$H!s|+!tm%f0Q!tD27EO3!so%Q!sg'!|^&N!sQ4F!%$M&!tm'N!tm,!t?&IO2!v#&7H!sf2g02\@S7J!t&0Q1{O3O6Q!v2$\g!s{&zQ5\!}|&!$|6B!{Z\!|a'zO2S7K!{GIK!s^,5\!{G-!$}/;!zt+!t5%L!s4$z!sc%2!$}J&!$}H%4O6!vY'A!vY2S7MQ7J!s>-!vU'!xI%7MQ7IO3g02^;S7NQ7DQ2<!v^J!vGC!~0+2<O2S7O!%#qB!%/b$2<!uU43!v',7E!}o&E!0wF%!z9$=Q!#_@$PO1!s3$KQ1=f0Q1S!{:&QQ!|T%PO1O3i2B1b!zv$Bg02^b!s_$!sO&P!sO&Q!{8&7Q!{l,7Pf0!{W+!{4%7Q!zr%7!t/%g02_j!sm'!vcIg02`KS7R!zHTg02`oS7S!w2$!zM%VO2S7TQ1<O3S7Ug02aRS7VQ6M!z''6!wA=!uX%@Q1tO3S7Wg02b9S7!,u'%!wU3O6O3!#@N%TQ2sO2p+06I!yj&=!s@+!1,:%Q7QO1!yy$bV!~^,Q!~^4YQ4n!vb$c8S7Z!xS$!s9%Q1sQ4nQ7Y!sD%\S7[!sA'O3Q7[!s{,R!s{2!se%2nQ!sv%!sN+S!tK4\!t80\!#EQQ[!#EQ%Y!#EQ_Zf0g02d9S7]g02eZS7^p+06Xg02g;S7_Q!#9<'XO1!#6h%V!#:n%`g02hMS7aQ28!#9g/XO1Q7`O3!uh,O1O4O2Q!sv&@!sv+nQ1Df3!#Ah&f!vL,W!vL4bO3S7c!sQ,28Q4ng02i^S7dQ7bQ5PO2S7eO2S7fO3n010!s#$20000S7gQ!tv0!tQ+7g!tv5!#HG@\!#HG[!0S'N1!yS0T!v,4h!zx'j>S7i!sP,U!sP4!,~x&!1,X+Q6fQ7jO3S7k!#50%kQ1N!,M@$7lO2O2f:!wZ6V!t%4mO3S7n!#3|$p-0!~p$!#FE6kZS7!vi$!s+/!#4D%f2Q!#Fa$2O2S7pO4f2!sA'O4f!#4k'O4S7q!#8U+!#Fy7!#<L:!#F2N7lO2S7r!#F2'sO!#F/+!tDQ!#:I@!%?`'2!s%O1!s%Q!154$!s$_S7tO2S7u!#HD$l8S7v!vD$2!xW$EO2S7w!uC&3|O2S7xO3S7y!v]+zg02l[S7{!v&7f4O6S7|O7S7}!#J4B!x2O2?!#ID/!#IF<!#I>$i2C4__x!}2%Ci2D4__p!#IZ$DS7~!{?,!#I`,!y=$80O!#I`&7tQ1]f2!u{%81O2S82f3O2S8!#?/+!{H$84Q1pf2!tr%!#Iy+!#J#'!s+$C!s+$DS85f0Q3x!#7Z$!}G5X!}G386O3S87f2p+04KO5!#<1,!#JT/XQ28Q5I!#JT%7n!#JT1@p+06WO1Q7nO3O5p+06IQ7c!#?D%7~Q!tfBY!tf48O3S89f3p+04L!tf4!#4L1!#7C,cO3S8!1<B%8:!#B]&87!t@$?Q1Df0O2S8;!#KQ'89O3g02m?S8<g02m`S8=g02nhS8>!#7f&g02onS8?p+06^g0312S8@!tG$pQ1Dp,1S!s0%Q1d!s9'!-~x%!s4%!#<c$!sH%yp+06Z!#CH$8A!s<&!#;R-[!#;}'Y!#;}$8B!1-x$1Df1!sV1@!sV&f1O3Q2t!#5M$3!s$1g031OS8C!s0$2VS8Dg033YS8EO4S8FO3S8Gg034]S8Hg035eS8IQ39!s%i6UO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8!sb$VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bQ51Q4hg036mS8cQ8IQ!sD%dg0385S8eQ!$xO$S8fO4S8gQ2pQ8=Q!v#$9=S8hQ8cQ8cg03:ES8iQ!v8+!t-%jO1S8kO1!#FS$8lQ8dO2S8mQ8e!#7O0!#z8$!18a%S8!,LA%S8o!{W$5TO2S8pQ1m!t+$:O1!sg$tO1O4S8q!tc%g03;MS8rQ2vg03<U!sI'!sQ/s!u6+Q8mQ8oQ3=!u%-kO1S8tO1S8uO1S8vO4S8w!sX-bQ5JQ4hQ8eQ5!wn$xO4S8y!sH'rQ6Rg03=GS8zg03>9Q1zQ!vs&!s|${Q8e!#O='!vs$|O2S8}Q8eQ4nO1S8~O4S90!uF+?AS91g03@IS92!tN$EQ4pO3S93Q92!u9&!vf&1Q!vT+94O3S95O2S96!tk&91!sW$!wu%!t?$6b!vy,97Q1m!so$1Q!1K~%98O3S99Q!sm%:!u|,!sR%!wM59;!sJ's!tB1}!$B~&1Q!%6G%9<O3S9=!t&&>!w$-!sR$!t&+!w_$!wR$9?O1S9@O4S9A!wW1E!wW$cQ8d!w]$HO1S9BO2S9CO4S9D!uu7!sS%iQ9@!zU$O2S9EQ!s[%F!v-&GQ1mQ!uy%H!tu&I!uy-G!uy:J!uy99EQ5HQ6lO3S9K!su&L!su-!sE$!zH+!ub%MO1S9NO4S9OQ2tQ8=O1O3S9PO3S9QO3S9RO3S9SO3S9TO3S9UO3S9VO3S9WO3S9XO3S9YO3S9ZO3S9[O3S9\O3S9]O3S9^O3S9_O3S9`g03AOS9a!#7o&!&t+'Q5[p+02R!#SH%5[Q!#SH'5[!#SH+S9b!#eC;Q!#e4+!#?OA!#bU05ZO2S9cO3S9dQ7VQ9d!#VqA!#?Z$!to,28f0!sl&eQ9eO3!#>F$f0p,1SO1!#;q-S9fQ1y!uU$!%ay$TQ5AQ2j!%Z|$9g!y6%hO2S9ig03B]S9jQ5[Q9h!umI!#G{p!vF13NO2S9kO3S9lQ71Q!#VD$7TQ10Q1i!yG%m!#De&9nO7S9o!#gPd!wU/!sS?9dQ6NQ7U!#g&E!#fz%9!#>>$!#D@$s!x4%!uZ%q!/a_$9rO2S9s!#g01!xW%t!#@`$9tQ7@!#g039u!xj%p+04kO2S9v!#Ae/3O6O8Q2XQ6C!10]$9wQ9w!t5$KQ1?Q9wO1S9xg03C@S9y!|:&]Q1SQ28g03D@S9zQ!#A4$_Q!#A/RZQ!#A/-[!u6$Q!#A+4\!#A+'Z!#A+$9{O3S9|!sQ%f!sY2@!sY&f2O3S9}!#A2:Q8CO3Q8DQ8EO4S9~Q8bO2S:0Q51O2O1Q4hO4g03EDS:1Q9wf0O2S:2O!%mM%g03EfS:3f0O1Q9zQ9~Q8fO2O3O2i2E2bs!xG$EO2eQ!#DY+Q8FQ8gO4eQ8<Q8=Q8GQ8qQ9_g03FcS:4!sN'!vZ$3NQ28Q28Q1T!#Cv$1WO2!}|$2S:5Q8oO2S:6p+03h!#S9/!}Io!#N#93O6S:7!#R%,74!{HC!#Ln%:8!#Ln&oQ2=f1!#]G$1tf1O2S:9!#L%3DS::f0Q3P!{%,3!#4r/:;!#fil9k!#f^H3N!#f^2S:<!wJ+!s%%Q!#Wc7Q!#VsCg03H8S:=!woP|!#4=Al!#l`,mO2S:>!#5q&:?O7!s}<!xk95O6S:@!t@G!#7;-3uO1O3S:A!tH+BO7S:C!#X^[7z!to;6O6S:DO7S:E!t&,!t|Q4r!t|%F!#7h&8!{FHC!{L%i2F4__p!#UX$Fi2G4__p!#>s$GS:G!y:2g03H\S:HQ1of!{t$9q!wl$O2Q1of3!s8&3wO!$0q'82f5!|G%28f2!#8v$:I!%xW+!u4$2S:J!#UhB!s+$F!s+$GS:Kf0Q3xQ1sQ3!/u=&:LQ3Lp,!%oC$!}6$Gp+04OO7!};1M!#`C2!#8T$6Bg03I6S:Ng03IbS:OQ1DQ3:O2S:Pg03JKS:Qg03K7S:RQ1DQ:PQ!sJ%4cO2S:SO3g03K`S:TO2O2S:U!s|%Q:QQ!sW$g03LLS:V!s1%M5S:W!tI$OO2S:X!sr&!#F+%O2S:YO3S:ZQ:PO3S:[Q:TO2!}Y'O3O3!}],!#b=;3!#b=%3O2S:\O4S:]!#b@;:^!#6xZzQ:@O7S:_!#acwM!{U$!#|b$!1vc%2S:`!}P+a!sfA:`Q6NQ!$&g'O7S:b!#B:_73!t_$!#Ch$8!x:&^S:c!t<&!#Cc/!1xd&O3S:dO3S:eQ7!x%$LQ1D!#;\%fO3S:g!uF+h!uFBgQ6NQ9l!#`rM!#`j&H4__x!~8%H!#;$&i!{l0!#`?$!#`5&!1tK%:j!#CN$f2!#=y'f3Q1WO2S:kf2O2!u>&lO2S:mQ1pQ:lQ:I!#`qCH!#;z&n!#_7+p+06[!}t'Op+06QO6!}t/O:Q2XQ!#C}-9xQ!#Cp2!#@q&pO2!#4K$!$3i'O4Q!#AL+Q!#AG0!#P,%2O3S:o!#nL%!#AI6q!#AI0sQ9^Q6@!sy&9z!sJ$!sr'S:pQ:pO3!sk4sO4eS:q!sn-wQ9]g03NAS:r!wU$=Q1S!uF&!$-c'8B!wY%sQ:6!$'h&=!v~%Q!#5Z$t!#L]+!#=h6!#3'$p!~X1u!#OdN9dQ!{R%!#h>%OO2S:v!sC&:`Q79!#F0%7V!|4/Q!|/+:vO3S:w!{o%!{d%x!#PFG!{-%S:y!uS&!#PR&Q9e!#fL&=O2O!ze-1!tm&zf0!ze&!#Pq&!zF%S:{!$3@$!z2$!$3?&!z$&8!#|M&SQ:sO1!s-$!2&]$7?!s>&!wa/9{!wa%|!$%J$!zd>_f1Q3=!zI&S:}!zL1!#Ji-^!#Ji'\Q!1|T%:~O3!z[,!s-$Bg03N^S;0!{l+:|Q3=Q9|Q9|f=!#Uo%9|!vR-!t2-]!t2+[!t2';1!$&X39|O2Q1y!sl$!#T-03=O1S;2!us$;3O2Q9jQ9|Q;3!#S~~!#S~:3Q6NQ!$-x'S;4O7S;5!#pnh!#8#/9O1O3S;6!#9M+;!#S>D;!{o$!#pX,2<O2S;9O2S;:Q1oQ:9Q1pf!&;\$!#Rx1;;f0Q:~p+06P!zg2!#Rt$!zM%!#N@'Z!#N@,!{`%1f0O6i2I1H!s^$I!#6GMm!sj+!zw,!#6B7v!#Pc$!#6:;w!#6:0yQ9\Q!#]j-!+08%Q5Lp+02b!#]j&L!zy,5L!zZ-!#Mcf!#]`$LO2S;<Q7VQ;<!#MnC!tW&Q5LO3!#Mq0Q1yQ5LQ9h!{n%!s1$!$:|~MQ71!u$/!sS?;<!#[-1!$:iD5L!#ZK$5L!#ZK%!$3`4S;=!#Z1$!yaC:0!%+F$!#WR$!yY=x!yYBy!yY090Q9[!#IF:!#HH'Q:S!s/'!#H3$=O2S;>!#H%$;?O3Q:TO2S;@!#H-+S;A!#H/E2Q:\O4f3!#Gz9;B!#5?B!#3~@!#Ft$7O2S;C!#}y+4nO2S;D!#5;'E!#HFB!#FNCVQ;C!su+F!suC!#I_-!#65D!tw-GO8!#QRO!#E|%!xG01pf1!ux&H!yV%f!#^z$;IQ!$#u-4!$#u$;JO2S;Kf5O2S;LQ1pf3!sd&M!#Es1!#Ey=!#~/,!#}~'\!#}~2;N!$CY%!#aU$\!#{^$;O!$Cf2;Pf7f=!#QO5Q1p!#Dm&}O2S;Q!s4'~O2!{n590!{n16Q9Z!{nF!#Qf$eO2S;R!s:'V!s+$XQ;>O3S;S!{|&TO3S;U!#Q+%!sl1!sa5:SO3S;VQ:YO3S;WO3S;X!#QgCpf1!|M$!|2C!#\N9!#F&E!$1#%3Q7xO3S;Y!s-&Z!#Pa,!-S@%2S;[!#6DG!t#%;[Q9kO3S;\Q71Q;Y!#6R+!#Rau7u!t30Q:@!t6E!#RC,!v]f!#_t%cO2S;]O3S;^!#49&pO2S;_O3S;`!#Ru1Q:eQ;[O3S;aQ:fO3!v|Oa!t,&94O2S;bO!#Sy,!tI+5E!#F&$c!#Rh/!#3dTS;d!|@0:H!#]B$Q1]f!0'?%;e!s-&ff2!#]a$:IQ;e!#]x&!#3z'1!sM$O2f4!$1O,f3O2S;g!#4%$1wO2S;hO2!t503!vy&i!vn$!#CM&X!#4c$j!#Se$;k!#_'&Q;j!v7&l!s4$i!v%%!#Su4!#S{>;m!#5'%!$NG$[!#T+&1Z!#T$,!#4M0!u$+!#4E%bO2S;n!u%+!s<&mO2S;o!u&&p!u&,o!u&&q!s4$n!u&+!#5-36!#5-0:Q9Yg03OhS;r!tQ&3Og03QFS;s!t,$g03R\S;!#a<%O2S;ug03T2S;v!sW'WQ!sR&Q;!0T]-O2S;w!&Q92!u]+5R!#7t$!#7z+^!#7z%x!#7z3yQ6!v,$zQ5UO2S;{Q98!#Q?,!#A>%!#oy+;|!v@&}!v@,|!v@&~!s4${!#e,%O2!&On4!tq>b!tq%<!$[C2S<1!tq%<2!tq%<3!tq5a!tq/<4!tq%<!#f<'Q<4!tq%<6!s4$3!tq0!&NK0!tq>f!tq&7!tq,S<8!tt&9!tt&:!tt&;!tt5e!tt0<!tt&=!tt,<!tt&>!s4$;!tt0!&M'0!tt>j!tt&?!tt/@!tt&A!tt&B!tt&C!tt5i!tt0!#`z%<E!tt,!#54%<F!s4$C!tt0!&Kc0!tt>n!tt&G!tt/H!tt&I!tt&J!tt&K!tt5m!tt0L!tt&M!tt,L!tt&N!s4$K!tt0!&JC0!tt=72!tt&!#AB,S<P!tt&Q!tt&R!tt&S!tt471!tt0T!tt&U!tt,T!tt&V!s4$S!tt07Q4;g03UQS<W!tg35!tg&X!tg/Y!tg$!td&ZQ5AO2!%>D&DQ5A!$Yi$<[O1S<\!#\r+!s}/6!s}&]!s}/^!uf&_!t$&`!uV%Q5AQ5RQ<`!t7$O2Q1y!s3,!$RN&Q7N!s;'!#w|%5AO2S<a!#Ni+!$ha'!tT+7!tT&b!tT/c!tT&d!tT&e!sp&f!t$%<f!tH&!tF%g03V2S<gQ!sN&Q1p!ux&2S<h!tK$!s7%!tK48!$%T$!tH-i!tH&j!tH&k!tH&l!x5%<l!s}$!tH/YS<mQ!sN&Q<[!wH'!yu49!u_&n!t=/o!t=&p!t=&q!u7&t!vr'g03W?S<rQ!sA'!t0+!uD5:!t0&s!t0/t!t0&u!t0&v!sm&v!w|+5RQ!s<'!s}8;!vC2!sw&w!sw$!s^+<WQ5!&qh%<xQ!z2+5S!yW0!sI+y!yZ%!s6+z!y],S<{Q7N!sA,|Q!yX/<z!xr&z!xr0S<}Q<g!s[,~Q!xh/!s[%sQ<z!x,0S=0Q<m!s[+=1!v|,<y!wK-S=2Q<r!sN,3!sN-zQ5S!sN,4!s_$!s=$!v2%!vd+C!z%3=5!}x%!}k+1{!}k%=6O1S=7!}k/p+07D!xL%=8!sj/9!v|&1{Q5RQ=9!wb%=:!v|%!s6+;!}[1!s>&!}[&!sI%<!}[5p+07E!tD&=!tD/>!sZ&?!sj%=?!s6$!vt'Q<gQ!sI&!t0$!uM$2S=@!wV&1{!t00F!t0&!$my,S=B!t0&C!w~%=C!w~0Q<mQ!sI&Q=6!}$2p+07G!sz&D!sz/E!ta&!xE+Q<rQ!s<'!sm+!ti/H!sm&F!sm/G!sW&G!|O/!s<'!sg2I!sg&!$t$2!y3%p+07J!y,%33Q7WO1S=I!tU%p+07K!xJ&7@Q5R!s7%!st%J!xL$!s8/K!xN0!s@,!xP&!sK%L!xP/p+07!#^m$S=M!x5&M!s6$!x5-!sK,Q1p!$l6%2S=N!x7&7@!so&!s_%S=O!wt&O!wt3!sK,Q7W!wv+p+07N!t,&!w[/!s>-!sT+!t7%O!t7&P!s3$!wG-!sC,!sS,!$q+%=Q!}A&1]p+07!$m8,S=R!x:&!|{'!sI%!$l^,S=S!|p1S!zW&T!|p&!s6%!|m2!s;%Q!|b2!t'%!$m;,S=U!st&V!wH&V!|W5!sI%Q!|L2!sr%!$gZ,S=W!sr&X!wK&X!|A5W!|A5!so%!$gy,S=Y!|68Y!|65!sb%!$gZ,S=Z!tS&[Q=Z!|-0!s?'\!sb0!$lr,S=]!sI&^!|+&,!'+0&=_!#9F'!s;$!#9G,!sK-`O2Q63!#9=,=aQ7N!sG-b!#9>/63O2S=cQ1pQ63!#9A0=dQ<g!s_-e!#9B/63!w#%!',n$!s\-fQ<m!s\-g!#8s+=`!#9C/hQ<r!sO-i!sO,63p,1!#9E,j!sa$D!t:$Df5Q6?g03WeS=kg03XKS=l!#BD&O2Q<aeS=mO1S=nQ!#qt,!sD%S=of=Q6?Q=kQ!s\%!z$%Q=<eS=pO1S=q!v;+f8O2S=rQ1pf!#L`$O2S=sfE!sf0!#32$Q=LeS=tO1S=u!sf,!}-$vQ1pf@!sN&S=wfMQ!t7%x!sO,HO2S=yQ1pfH!t7+zfUQ=m!$o9,fPO2S={Q1pfP!uE&f]!sI$S=|!sL,XO2S=}Q1pfX!uk+~!$>A1!$>G/!s%5!#bf78LO2S>0!s:1JO2S>1!s:06UO2S>2!#bS0WQ1D!xV%>3!#c^&hO2S>4O3S>5!$61'XlS>6!s1%YUS>7Q1!#:Z->8!sb'fO2S>9O3S>:!t7666O2S>;Q;>O3!s?&>3!#dX$><!$H7/!#d_6!uQ&KO2S>=!s:&!tc$Q>8Q>2O3!s:'5!#e~0gO2S>>!sC'9!tf0>;Q:S!t[0YO3S>?!t[6!$8BG!#oE/|Q1D!zj$>@f8!#oC,!s2-S>Af8!#ou15!s`&7O2S>BO4S>C!$tB3!#pU64!s^&!w'$DO4S>E!#pb-S>F!#gLD!$8kc4O2S>G!#nk&>H!$BP::O6S>I!$u1y!t_/:O2S>J!t_+K!saA>J!#s$+!{}%L!#hdK!u8;!%-eTQ>LQ!%-B0S>M!#s5I!#gb$!ur$3YO2S>!%>`'bO2S>OO3S>P!$2u+!$2o$>LQ73O3S>QQ>J!#h4'O8!#j?C!$K;P!xy9;O6S>R!#|eA\Q71Q!$KK+>S!$KK<!#luF!#ne&S>T!te;<O6S>U!xgH!x9@G!#wf0>V!suaNQ7VQ!|p-W!|PxO!|P$w!t4+X!vD;=O6S>Y!#qi~!$~-/rO2S>Z!#t0$>!x3,\!tm;>O6S>]!#rH~!#rH-!#rB&98O2O3S>^!#r+3w!#r+$>_!$<b$>`!#r/M>_Q;bO3S>a!s}-3Q:>O3S>b!#qw,S>c!#q|$!s$,!#r-Li2J4__x4!s4$Ji2K4__x5!s4$Ki2L4__x6!s4$Li2M4__x7!s4$Mi2N4__x8!s4$N!$#Z%B012F!s+$Gi2O4__p!s~%Oi2P4__p!s~%P!#A6J1oQ;g!#<@$dQ1oQ!#D2&!#E8&[Q!%<k&S>e!#WG'f!#j,$!#Hf'f3O2f:!#M&,!$SO$<Q1sQ28f5!$R|$>f!$SY+Q1sQ7tf5O2f!$@j$1pf7!%;B%KQ1Df;f8O3S>g!#Ct&!#JT$f:O2S>hfAO!#u80<!#u8%S>ifCO2Q1x!#fv'f9!#f70f:Q2OO2f;O2S>!#ts$O!#f/&>!#tp$!s\%1mO2S>kO!#to:!s+G!#u;6J!s+$K!s+$L!s+$M!s+$N!#uY$!s+$!$Ue%!s+$O!s+$P!$Un$65Q1sQ3OQ3wO2S>lQ3LQ1pf!#Z-$f[fM!%'F%!'Q?&f?!#vI%7ff\f6f2fafsp+01Cp!1mk%2gp!&yw%7\OF!#vX-i2Q2H!$5o$Qi2R2H!%'j$Ri2S3H1!s?%Si2T3H1!s@%Ti2U3H2!s@%Ui2V3H2!s@%Vi2W2r!'Hg$Wi2X2q!s2%Xi2Y3H28!s3$Yi2Z3H2!#x+$Zi2[3H2!$M;$[!sk'\3H2!s`%\i2]2r!$be$]i2^2q!s2%^i2_3H2!s3%_i2`3H2!$?=$`i2a3H2!$q4$a!tr'b3H19!s3$bi2c2r!sR%ci2d2q!s2%di2e3H1!tr%ei2f3H1!tr%fi2g3H1!tr%g!s+$Ti2h3H1!tr%hi2i2r!t?%ii2j2q!s2%ji2k3H1!tr%ki2l3H1!t:%li2m3H1!sM%m!s+$Si2n2H!tq%ni2o2r!v~%oi2p2q!s2%pi2q2H!tp%qi2r2H!to%ri2s2H!tn%s!s+$Ri2t2H!tm%!'P,$4i2u1q!s1$ui2v2H!te%vi2w2H!td%wi2x2H!tc%x!s+$Q!s+$Ii2y3_H!$@D$yi2z3AS!#4-$zf1f0O2n20!%BQ$1012!s/$00!sF$Ii2{3_H!$;T${!sSE|3_H!%6|$|!sS+1!sS;}3_H!s3%}!sSE~3AS!t$%~!sSD302_HpB0130!sR?!v8$312IPpB2131i322IS!s2$2!$$<297O2S>m!#4Q$!$#~&!$#s$>m!#s6'!$#s3:!$#s0;Q9XQ!$nx+!'4c$Q!#lD'8!%T;2!#F8%nfu!$k~i71Q>!%S^D!#Y}$b!$k~3>o!$mUl!#Hh%4O2S>p!t`Dp!t`$4!t`5q!t`g!#?K%OQ>pO3S>rQ71Q!$iD'!vE?28!'9n%2S>sQ:J!tn5t!#X5-Q!#Wu;S!#U'2;>O3S>u!#Ux%v!$DP&>w!$<@9dO2S>xQ!$Dz+>y!$Dz,>zO3S>{!v<+!$DFD!$C[D!$JN]!$Cr'>|!$f9$>}!t<C!$DDE!u$,!tiW>O!#E1/!#P<$~!#EzG>~Q6NQ>r!#E^,!$E?YB012F!yB3;HQ1oQ84f4O2S?!34m%f2f3O3S?1!#B=/5!$8v$?2O2S?3f7O2S?!%VX$sQ6bQ28f4!#3Y$?5!#iN$?5Q>s!#ApA!$7g7!#A4$!$oj%pQ;N!$VJ$?6!#@f$;NQ;Pf7f<!$E@&9!{}-!$dsO97O!$ds:!$dT>9;!$dT3WQ!$cv-9>Q9VQ;rQ;uQ;vQ!$7-=;yQ9<O2Q!$6&&;~Q;zO!$5o@<1!sZ%!$4k&<6Q<!$4XB<9!sZ&!$3Q%<>Q<:O!$3>@<A!sZ&!$27%<FQ<BO!$1|@<I!sZ&!$0u%<NQ<JO!$0b@<Q!sZ&!$/[%<VQ<RO!$/H,Q<WQ!$-x&!#qk'<^Q!#qY-!$-A%O2Q<_!$,r1!s@%!#qN/<d!za%<d!s\&!sU&<gQ!$,\%!#q1/<j!th&j!#pl3!$+i%!#pl/!$'f%!#pZ1!s<'!sP+<uQ<t!#p=-!$'<%!sB$w!s+$xQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q!$#Z3p!$#T'S?7Q!#yH-!$#4$!#yH,D!#l4'8!#pG,?8!#y;%!$#Y%?9Q!#y3-=!%tT%==!#x~/S?:!#y%%!#~r%?;Q!#xy-=A!vY%=A!#pF0?<!#xo%!#~G%?=!#xr2!#}d%?>!#pT-??!#xx%!sD'@!s],=Fp+07H!sR,A!sp&!#}g%?B!sL$HQ!#xg-J!#t:,?C!yz2!sI%K!sI/D!z40?!%tz%?!|1$y!s6,F!zB1!s>&!#xj8L!t-/!$#8$S?H!#6B%H!z_4!sI&!#xj8M!sr/I!sr&J!wI%?J!z|4!sI&!#xj5!%ui,S?K!{67!s<'!#xj4!%x<-?L!tS&MQ?L!{S/!s?+N!sb0P!sb/O!sI&P!x#$_Q=aQ=bQ=dQ=eQ=fQ=gQ=hQ=iQ!#v00Q=nQ=oQ=qQ=sQ=uQ!#t2$!#sa%!#s}&!#sW%U!#tK$?Q!sB$!#ss%!w8%S?R!#sMJ!#Am1>4!s/'!#p,,;WO3O3S?S!#q=9!#s]'!sd,:Q;T!#qo=>2Q!st-!#pV+!%%tG6!#o<%5O2S?T!#oo3!#o;]!#n[<8O6S?U!#alE!#iuf9O6S?VQ!#iH>>TQ>I!#hXF!#cBV!#jy$!%y_,!#F:?!$W&$!%ftL!'a605<O1!s$GS?WO2S?X!#kr/O7S?Y!uxC!#j}a!$e^$!#j}'!#IuY>XQ>R!sd]\Q>U!#i%~!#i%7<O2O3S?ZQ71Q!#heI!#hW$!#J>'!#Ii+!#IqYJ!s+$K!s+$L!#J'/B012G!s+$O!s+$!#gXFoQ;gf6!$['%of8!#CK$f3!#f]$?[!#f]33O2f9!s9$!#ed'4!sS&\Q2<!#::%Wf4!s]%pf6!#g%-4f7!&&Q+!#f~%9O2f>O!#f{0;!$]5&!%g^%!$-F'w!tI18!#EB$!#g/'9!#g/$:O2S?]!#g/0?]!#g/'8Q6bO!$\u<!s+A!#f~H!#frD!#fg'!$B#%?^!#ff2!&l}&7^fSf5fkftfzp!2b:%2_p+0!#AF$TOC!#MH-!s+$!#`[$R!s+$S!s+$!yw%U!s+$]!s+$^!s+$_!s+$`!s+$a!sJ-b!s+$c!s+$d!s+$e!s+$!+49$g!sz-!+3l$i!s+$j!s+$k!s+$l!s+$!#cx%!s+$n!s+$o!s+$!&:C$!#c'$r!s+$!#cT%!s+$!#cN%!s+$u!s+$!%R|$w!s+$!#c7/!{Q$y!s+$!#c%C!s+${!sLH!#bsC!s+$}!sLH~!sLG!#b_DpB2131p!#bS1;!#N-%!#bH0;Q!{J+!#RN3>!#bH0AQ9Ug03Z6S?_!#bM16g!#CQ'6Z!#CQ+!zo&`Q>nf1fS!#]N5!%738!#@<&!s632!$pu+!#@F,O4O4S?a!#\mCG!#98Y74Q7|O7S?b!#},~!#},+1^O2Q7x!$mu+:@O7S?c!#\zB!%1iH!#dH'O7S?d!#9PQ!#\=7pf0!$yv$?eQ1oQ:9f3O2S?f!#7O/3!#\5%gO2S?h!#EV$i!#9M$!$m]$64!#6f;!%Lc7!#5v$!#[c+f7f<!$yx5g03[AS?jQ?`!&-v3g03\_S?kQ?`O3S?l!#N:%l!#94&!$yq4!#cv,!#H2<3Q7p!%%w0S?m!$8t93Q:]O4S?n!sU/O!$8g~!$8g$vO2S?o!#db&?p!saA?oQ6NQ!&/+'O7S?q!#DG_?oQ7VQ!&Ol'!#B{C_!{bF;GO7S?rO8S?sO!%&qc!%Ii+7lO2S?t!#@%'3f1O3Q!z{+;M!ztH!$tS&?u!zw$f4!&%c:]!#6=3vO3f7!&%b$P!{C1!#8=$!%%Y>>v!#P61S?w!{%+!%R=D!#ITE!%Q,+?x!x6N!#itB!$;Y'>OQ:`!$;K,!xGc!x2$0f!v%$yQ1oQ?h!#i|$z!$-a+2!$-a'6bf!$P4,!xJA!%/y,!#hz$!#hv%!%Nk/f0O=!%?LM}!#wW%!%NmG9@!%8v@9A!#=g0DQ9T!%?Q/!-WX%Q5Ip+02f!%?Q&I!vW+Q5I!%v=,?{!%FNH!#MOM5HO2S?|O3S?}Q7VQ?}O!#v1@!xc%!to,!%v=$!sl$~Q?~!x$$!%v=:@0Q1yQ5IQ9hO2S@1Q9j!s4%!%Hu^!%tUg!um-!#6E?}!%tUR@2Q1DQ!%t54HO2S@3!#;G$@3!#fi/!v_%S@4Q!%t$:!%@uFE!%@uD9C!z}BD!z}1IQ9Sg03^=S@5!#O@$p,1S!%RB$1WO2S@6O2!uQ&7Q:6!tY$5!$vU$@!sR%42!s,'+01P!#6G<NQ:P!#{f,PQ>x!#_h%O2S@9!#6n+;T!%81G!s1%:]!#>40S@:!#>7Y!%a$I!&E]'@;O7S@<!#YI\:@O7S@=!{Q`!%al3Q73Q:eO3S@>Q!~b$@?!u#+!%nnA@?!%a9Y!#8w-S@A!#>C2!%Q4&7lO2S@BO2S@CQ?z!|M%!%a4&f2Q:k!z%+DO2S@E!|W$D!%a&N@F!#97+f3p,1Sf6!#975S@G!tL%!zx$@7!}j&7!{e'4!zQ$H!zX%Ie!{?1!{BH!$[V$!{B$!#>v,@J!#>vM!%in[:aQ:DO7S@K!#_u+h!$%-\S@L!ul3!%fN&f5O2S@MQ:m!wdG!s+$FS@Nf0Q!'B0$[Q1wO2!%e{>!%FH1!ww%:6O2e!wV9!w$~!w$/DQ76O7S@O!#BjH!$MG/cQ!}\&dO3Q:`O3S@P!$Lu$@Q!~',:`!%D8$@R!#C<^!x/&S!x/8f5!}N%1wO2S@TO2S@U!#X6%!#`o$2!#8Q%Vf3O2!#`_$?[!}@I!xZ'Wf0!#;j$!xK$O2S@X!x]+!%>b'!x]=Q@8Q@HO2eO<!$=P3GO2S@Y!$=P6@Y!$=P<I!#;F0JQ9RQ!&,J4@7!&,%$:;Q:<Q:MQ@G!$/COGO!$/CWJ!$/C3Q!$/C0LQ9P!#vX4!xF,!#4@=!#uO%xQ;>!#um'!#4K-!#<Q<!$ej84O2S@ZO4S@[!#S~P!#4E,!#;yS!#t_97O6S@\!#oE[?U!}uA;[!%x:/S@]O7S@^!#6\+!#oS8?V!~tS;[!~t$S@_!%o+$!%Ki&!#=Z'!%KSYJ!~m/!s+$!#ny%S@`!#ns<oQ:9!xU%aQ1oQ;Kf6O2S@b!#nz%pf4!#3A%cO2Q:Hf:!#3C/5!#3C%d!#3C+!#>#$3Q1X!#>#'e!#]GI!#li-!#l]5S@f!#3o$!#FA+:kO2Q6lO2S@gQ!%@&-[!tg&!,qN$!%hO%2Q@X!$;:$f3!#@7%i!#:3+!#?1/!#4X$;!#4X/!#4J2EO2S@j!tM$!#4J2j!up$!#4J7L!#4J0!&I/'Q!%w`5!&[o%f1O2S@kO2S@lQ@7Q!%wNA!%w9P?}!%v\&v!#V>$3S@m!%v~273Q:wO3!#EC%n!#PyG!z_%!y~'!#Q&%Q?~Q!u@%o!y@&0Q:z!y@+p!#Q=&!y+%f0!w[%O!%v[1S@q!sx$!vJ$@l!%v^$@7!#B]$r!%va0!vb'!wT$S@sO1S@t!%vc2!%vF9@p!%vF$f4O3S@u!%v;4Q!%v6,@sQ3=Q9}Q9}f4!%v6&}!us-!sz-]O1f!w0$v!%v'4}O!%v'$}Q!%uh'}!%uh'!#m#=!&kkC!%tz,!#69:!$IA+;!&7pQS@w!tj,;:!&+<2{!#ITCDS@x!#[_,@uf5!#`W$!&c;0!%t^0!#IQ$V!yV&O1S@yf0!#I}%!%tRM9E!sh+!%tR@9N!#T$AOO4eg03_TS@z!~A%O2O6!s$Eg03`5S@{!ss/!&UR%gQ9`O3O4S@|eQ@|g03a<S@}!sB$!tK']Q9~!&cd$8=Q9O!s/'!&V>'!&Vi'!&V{&!&WP'!&XL+!&Y&&!&Yb+!s\+!&ZT&!&[%'!&[y+!&\v%Q!&]x+w!se3!&_b&Q8g!#5C&!%$4+S@~!s3,!s$3SA0f0O4Q!v6+]Q9~QA0O4SA1eQA1g03bJSA2!~l'Lp+06`Q2qO2SA3!~t$hO!'f#%!sI2sO2SA4Q1SQ;OO1O3SA5!sL5!5-_,O3SA6O2SA7Q1eO3SA8!sU<f!sU&9O2SA:Q1nO3SA;Q6!s6$<O2SA=!'%}$VQA2QA5QA=f;!s1$8QA<p+06T!s4$;Q!'y<$SQ1Q!#wd$!'#Q%!tC$!uV%!&Pa'`!&PaS[!sH&;O!s/'!&j6%f!&jF%Q@vQ!&OyGA>Q8lO2!w01!v{%9zQA>Q8{!sD47!sD-b!sD4:!sD-eQ1mO1SA?!sL&69!#<I$O2SA@eQA@eg03beSAAQA>!xL&pQ6Y!#tg$cmSABO2SACQ!,2|$ABQ1PQ8lO4Q2pQ!s=0[Q8{!s=6VQ8b!s=6fQA?O4Q2tQAC!v@,SADO3SAEeQAEQA!'OO$LQ1!+Ev$1!&ynR!s%~Q12Q2;!$:sD!s$_SAFO1SAGO2SAHO2SA!%vf$!$Hq'dO2SAJQ1pQ1dQ!sM%KO2SA!$M-$oQ3q!vX$!2r^+2DO1SAMO2SANO2SAO!sv/p+06\O2SAP!#Vy%\!#F:$AQO2SAR!tI1y!#3V$7@O2SASO2SATQ1pQA!wk'AF!u7%UO2SAVO2SAW!sg0:~O2SAXQ1pQ:~!$Y7$AYO2SAZ!sM/f4O2SA[!#Go$7lO2SA!tp$!3;~/Q@uO2SA^Q1pQ@u!sr&_O2SA`!#3;%aO2SAbO2SAcO2SA!vU$eO2SAfO2QA2Q3LQAH!#DC%:8Q!&U`1nO!&U`/!#?0/!#k~T!#X}:7Q9n!#N\-!$&@D!#o0$!xe%!&EZ&!#?ZGDSAh!#?T&of1Q9rO2!#X5$AG!#kT0!#?A%Aif0Q3L!v/:O4QA2QALQAf!s/$JQAK!vCy!v3AxQ71!#~&,:7O7SAj!vpI!$et%^!veRk!ve+Q1sQ3|f0O!2\O$Al!|7']f1!%si$Am!vz9nf0Q3J!#M_&52!z+~!z+/!#jQE!&iO'O7SAo!vgI;^Q6NQ!zNTp!zN/1sf0!3D{&AqQ1pQAm!zY<r!#R3$3|!v`$O2SAs!vj;!zg&OQAe!~T$qQAN!~T3!,Pu++04S!wR~!wRR!~K%3r!'L=-!#32TM!se,!w_Jt!w_5!5Fl%pf1!sw$!w[7uf0Q3q!vi>!wQ&RQAd!s/$PQAQ!wQ2!#9z$^Q1w!#Ct$^p+06T!wX~!wX/76!v~-76!vLKv!vL/7<O2Q@T!v>7w!#fq-^!uV=!vE&WQAc!s/$TQAVQ!#Ui%p!5Gq&Ax!#=--f!#4/%yO2SAz!|K$y!s8%{!sJ,3f!|j$|O2Q7!-Du&3SA}f1!$Dt'00120!$CZ'!s+%12B!s+$3SA~!tU&AxQAz!uY-B!s+$3SB0!&N\$^!'N]K!#7GC!$#i-!wU;Q=L!$y}1B1!vq&I!u$,1oQAzQA{!v<$|f2O2QA}f0!urJB2!ur-{!ur73!ur'AU!urm!}y&U!,U~D!$~q$AU!$}%3B4!v&'!yo&ZQAb!s/$XQAY!}64!&Pz/`!&Pz'^!&uq$B5O3SB6!$S&$B6p+06R!}T~!}T/;4!}T-;!&rqJB7!}T/;!5Tm%1!u7$!}[6B8!}['QB6!uY;!vf&]QAa!s/$[QA\!#vt5!#\\T!$I;D!$?S-4!$GDVSB!#xi1oQ2=!&5|$oQ82f4O2SB:Q84!#\g@!s+$FSB;!${X&f6!#Hy$B<!$#J$6f9p+04R!$#F0!vDh!$BD:|Q!'L/F!v`/s!v`Y=!v`2f2Q80O2QB:Q?t!vVI>!vV&sQ1tf6O2SB?!vV?!z0&`Q69!s/$^QA_!}p&B9Q!wL,!#d_/`O1f6O3SB@!{T%,2spQB@f7!w_~!w_:!}r0!w_E;!{AZA!w_5!~P$B:!#e%$!~S0!wf@B!wf-QB@!v\BO4!#\\,!#\d/!#=9%g03e5SBC!#\f%a!#\fS\!sH&A!sQ':~!#\f%4!#\f&u!#\fHBDQ8`O2SB!'fg%BEQAGO!$dL&!#?9&BCQBDQ8aO2SBF!sO&F!sO>jO2SBG!sO&G!#EJ$!sO8kO2SB!$y?%BH!$R''!sO5tO2SBI!sO&I!#;I$!sO8uO2SBJ!sO&J!'MM&!sO59?O2SBK!sO&KQ!'[C$!sO7MO2SB!&Y@%BL!sx'!#_%+!s$'SBMeQBMeg03f9SBNQB!$#L$Y!'_+$O2SBOQ6\!'_:%8`QAGO4SBPQ2pQ!s@0a!s@&Q!s@4jQAMO4SBR!s@4kQ1wO4SBS!s@4tQAUO4SBT!s@4uQ2<O4SBU!s@39?Q7lO4SBV!s@4M!sZ&WQ2tQBOO1SBX!yx3SBYO2SBZeQB!&R2%eQ69eSB[g03gBSB\!{_&b!{_T]!sH&;x!s/&!#@,-_!#@,']!#@,%]O3SB^!|%&5!sY1@!sY&f5!'Q%<!|:0QBXO2SB_eQB_QA2g03hKSB`!#jv%a!uJ&c!uJT!tn&!#_6%_!#_6$Ba!s<&B6!u5&!s-&QB@!~8JbQ6\g03iSSBcQ2nQ93Q2vO4SBdO4SBeQ1oQ!u4-!sU$Q!sP&2Q!'O+$98O3SBf!s^&gO4SBh!s^?5!sP&iO4SBj!sP?9!sP&kO4SBl!sP?=!sP&mO4SBn!sP?H!sP&oO4SBp!sP?K!sP&qO4SBr!uHA6RO4SBsO4SBt!szA!sP%uO4SBv!#bT$BwO2SBxO2SByO2SBzO2SB{O2SB|O2SB}!#bY$!#3t$5FO2SB~Q1sQ5!&F<%C0!#Gea!#^9Qc!#UoPC1!tg&!#^$'28QAm!&P&%!#Gu5C2!#]~04!#JJo!#]5K!&X9$U!ucR3!uc'qQ!$-B$Am!&SC$7@!uc94f0Q!#\w,4!#JT3!#9_'!#|4$Bb!&TC$C5!v`&!t6&C5!t6,O2eg03jYSC6QBbQ93O2eQ2np-0g03k^SC7!zM&BdO3SC8g03l;SC9!zq-g03m?SC:!sO0;O4Q!sy%C;O2!'sG,101eQBeeQA2QBhQB}!zo,!&JJ'!$2Q'^!&I_-C!&OA%C=!&J8$C>!$|f'!uM%>!$?:$7@O2g03m\Q3`O1SC?!t,&3aO2SC@g03nASCAQ1V!'UK$CB!#R;%1VO2SCC!|M'T!#=8$1t!t=&D!#Ca-SCE!sN&!s\%FQ69g03niSCG!t$%f1O3!#U?$i332HapB0133SCHQ!sS$!t4'!t%$I!x],33SCJg03oMSCKp!&-z'CLQ!40D$!&-D%Q=c!t]1MQ!uI%3HO2SCNQ!u>+3H!u>+3I!#Ev0SCO!t[&!u'%3H!u',!t}'P!t}0!sh0!sF$Q!tF&!u}%RQCCQCF!vo'W!t>3S!t>01V!t>5T!t>0!sh0!sF$U!t>&66O2SCV!u^,66!u^+67!tF3W!tF066!tF5X!tF0!sh0!sF$Y!v~'vO2SCZ!v~-v!v~,w!tF3[!v~1v!tF5\!v~1w!tF3]QCKp+06k!#7h%^!sP%!s9$O!|H'!sA%_!vS'yp+06m!s<&`!tb3aQCK!$k6%l!%>x,Cb!$k9$Cc!sm&Cb!t-+!s?%d!t-+!se&n!$ku1!t83e!vR&5\O2SCf!vR,5\O2Q=L!sT1g!vJ05\!vJ5h!sH'_!vB1i!zB'zO2SCjQCCQ7LQ=<!t-1k!z:1z!t-5l!sH'd!t-1m!t-'qO2SCn!u>,1q!xj+1r!ut3o!t>1q!t>5p!{R1r!xj3qg040>SCr!#5k-72!''P2SCsQ5U!ws+CsO2QCI!w1'!#6P/74!sc5!#43$!u41QC!&G:$y!sZ%!y`%u!&5~,Cv!y'&w!tD'vO2Q!y9+<_!v+3xQC!&O>$UO2SCy!tl'S!tz0V!s\3z!$MB?!%C\'x!s/&;>Q:ZO3SC{!%Cj3!$M=2!$M87:\O4SC|f4!$z],C}!$Mg'@[!%&Y0!#?#B!s=;!#ApD!$C/-@_Q>ZO!':y%C!%^A'!#X=A!t3G!'4/-!2Ih&O3SD0!t2374O8SD1O8SD2!#Y^C!%c0}>Z!th&SD3Q!$PG]!#F:F!&'Y'D4Q!%HP0!tvF!&%:&SD5!%?h_!$Oa0!$OU8!|I$!~B%@6f3!$M0+CI!#e>'SD6!~7&!$}R$!s[$f5O2SD7f!4Oz%A[f9O2SD8!sy+f4!#B@%SD9!}N/!s+2!#]z0!$OX;!#v}&76!$at%P!&sw&!#FP%76!#4\26!#4\3D!&lw$!$~P$jp!-5@%6l!$O>&i348__sat257pB2134i35!s8'8!s8$5i36!s8'9!s8$6i37!s8&60!s8$7i38!s8'!%8[$8i39!s8'2!s8$9i3:!s8'3!s8$:i3;!s8'4!s8$;i3<!s8'5!s8$<i3=!s8'6!s8$=i3>!s8'!u&%>i3?!s8'!u&%?i3@!s8'!u&%@i3A!s8&7!u&%Ai3B!s8'!u&%Bi3C!s8'!u&%Ci3D!s8'!u&%Di3E!s8'!u&%Ei3F!s8'!u&%Fi3G!s8'!u&%Gi3H!s8'!u&%Hi3I!s8'!u&%Ii3J4cstr!s4$JQ<WQ!#I1%!&j],UQ1tO3SD;O1SD<!$Pb+!#Iy'_!$UL$D=!xt0>!sG%Q5UQ5RQD>!#9M$D?O2Q1y!s6'!%\>0!s;&QCD!#M>+!%x5$!t:+`!z,5@!t$&!&ic%DA!#;s/Q<gQ!sI&Q1p!uD&2SD!+@<$!s7%yQ<5!sk&!&_J%D!&_J4!sI&QD!+0L%!#Lw2b!#Lw-D!&sD%DE!s~&F!%\U1!s?&!st,!u^2c!u^5G!sq&HQD!&_U/!s?+I!sn6d!sn5!&sb%D!tE$!%ah&6f!#E>,D!%][%DM!%ak16g!sL/NQ!%ak-D!+W<$!xM&!+WI%DO!%ea,DP!xS$!sA'Q!%an76h!t1/!&]&$SDS!xJ&S!#FC/SDT!xM$!sL'U!%at76i!sx/!&\D$SDW!xW&W!%f?0DXQ<mQ!sL+Y!%az46j!su/!&Zi$!%fJ-D[!xN$!&[&%D\!%b$46k!sh/!&[0$QD]!sh,^!vn$!&[I%D_!sb&!#It&D`Q!&jm'C`!#Cw,Da!sG&b!%mf,H!wk0!&y_%O2Q<I!w`/cQ7N!sC'SDdQ!&ix96o!#E>$De!tE/f!s]&g!wk&g!wk2h!wk$!sL'iQ!&is:0!t'&j!t'/k!s]&!&sz%D!&sz0SDm!wv$!sL'n!&iy81!t$&o!t$/p!x%5q!x%$!s?%SDr!%o;,QQ<P!sN,s!vj$!&{U%Dt!}-,!t=%!%,w$SDu!&s-2DvQ!%o<'!#I%%Dw!%o</5!wu&!%o<'!&{6$O2Q<X!ww/x!%o<%!&{U%Dy!%o</<]!wQ%<!$H8$!vL,z!%o<%!&{5%D{!%o</<!#P]%<b!w'2|!%o<%!&z>%D}!%o<2!&y2%!vj/~!%o9%!sA%SE0!sZ,<np+079!sR+E1!sm&!&xe%E!%s3$sQ!%j>Tf=Q=tO1SE3Q!%X},!u{%SE4fE!%j8$E5!sE$!&_|%!zm%SE6Q=xQ=zfU!&`j/!#9D$QCDeSE7O1SE8Q!%jt,!sD%SE9!#|--!#L{J!&-:':SO3SE:!#M:,!$sb$ZQ><O3SE;!#l\%!%@{1E<!#MJ1!%Ph2C|!%Pc'!#MY+@[O4SE=!%HW~!%HW'hO2SE!&SO'E?!%%u$E@!#M2C!t^:!&X,UD0!&X,2EA!#JHHC~!&Wa2D0!&Wa$EBQE>O3SEC!#gx+!#LVX@\!$BfA!%DT$ZQ9kO!$H+0SED!#MtD!$vI,!t5@!&PL%!#j?&SEEO8O8SEF!#M-~!%eL$4O2SEGQD;!&Mf+EH!#E=/:kf4!#@M&EI!#5x%5Uf2O2f5O2SEJ!#AF'1of7Q1sQ?\!+3]$EKO2Q1of9Q@c!#53$28f4!#hT+SE!#]y/!s+2!#MMISEM!$Bw,7HO2!%cY%!#YB%ENfS!$Rc%7HfTf2f!-H0$p+07>!$uE0!s+$!%c<~!%c<~!%c<U!#oy8pO2SEO!#mR0EO!w|,O2e!#ny%Bf!#ot'Q!#oo+gO3SEPQ!#oj/Q!#oe+!sE$Q!#oe'EQ!#oe5h!#oe$jQB|!#oe+C=O2SER!t`&C!'?\$!y^&S!#8O;!#8L1;>Q:[!#7r5T!#7r'!%5uf!%+9[74Q@\O7SEU!#YEN!#^F%P!#^A$EV!#3N'WO!&=-^B0!|m$X!vt683Q@MQ!%;2$7O2SEY!wk&E!#pQ1!~+@!}~2Z!$PO'`!$cK$E[!#XS&!%5m,`p!/P~%50p+06V!&<Y0SE\!xy2!y&E>x!y&,SE]!sE&E]!y6,O3SE^!y8O!&#TO!+5FB@RQ!&j0/E_!&#f<:D!srH!+6#'E`O7O7SEa!#c=C!uIP!#<GH7y!&f]$Eb!uW2c!uW=!%4BB!sr&!uW,d!uW%e!}H[zQ?VO7SEf!sgZ>I!%AJ$Eg!~1I!%@{%!#>K+hO8!}}e!s+$!%}$%i3K4__p6pB013KSEi!|:?!%}%$3!#=S%1!%|T$Ej!&bd$Ek!#=w$4Q1sQEj!&a3$El!#Hc$m!sb&6!#7X%?g!%km$En!%}f+!#>n$En!+9x'SEoQ!%6R$9O2SEpQ1of;Q;hO2SEqQ1sQ;lQ7@!#3j9!#3pI!s+$!%{P%pB1!uz$r!$Z{-`O2SEs!+:M'Q40O2SEt!#59%!s4%uQ!+:]3!#4I$Lp!/fW&T!#4N$=SE!%X&0!#<d7!vm$w!#BE%x!#<g+w!#;,+O2SEy!#<j&95!#<j6iO3SEz!#<j;!sE${!#<j+{!#<j5j!#<j$lQB{!$,Q5!#Sp$Ba!#Sc2E|!&N#$E}!#BT%~!#?#1~!#?#+QC?QC@QCBQCEQCHQCJQCLQCMQCNQCOQCPQCQQCVQCWQCXQCYQCZQC[QC\QC]QCRQCSQCTQCUQC^QCaQCcQCeQCfQCgQChQCiQCjQCkQClQCmQCnQCoQCpQCqQ!#xw$Dv!ty%F0!#bw%!uX$F0!#xd1<Z!#cQ/!#Fa%CwQCxQCyQ!#vy:!#?Y5R!#9^+E:!#PX5!#vyE!#PV23Q?TO4SF1O4f5!#vq+!%Eq95Q@Z!sO1O!#wB}>PO!#uu1D1!#N`[>|!#tvG!#Mu@N!'vp/!#8W]UO7SF2!sgZD3Q?V!v4/!#uQ'!#OKYK!#855!zR;!{=%?5O2Q!#uA'!#CE$6O!%t'&6f3!%,g$?3f9O2SF!+x],7O2SF4f;!|>+28f5!#8S$F5!#75?!#O3BK!#7G4f0!#C~$Q1!'xO+77!#f6,F6!#3|$F7!$cP$<d!#u~'QF7!}t$e!}t$f3fWfX!#ub+O=!#70+3!#r,$!#qy$!#qm$!#qa$!#qU$!#sM$!wT$3!wT$3<!s+$!sb%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!&/p$JQ<WQ!#63%Q!#r?-!#fw-`!#LT$F8!#6t2F!'f=%F:Q!#rN-F!'fL%F!wu$y!s6'!#rN0!s;&!#rN5!tI/a!tI&<!tI4=!tI&!#sb%F!'SI%F?!#65/Q<gQ!sI&Q!#rU2!'j8%F@!yk%F@!#rU4!sI%!#rU2!to/c!to&!,Bv3FB!to&C!#85%!#ra/!s<'!#ra1!t$/d!t$&D!t$4E!t$&F!sj%FF!#rp-!s<&SFG!s}9e!s}&!'SP2SF!'gf%F!#s&%F!tf$<WQ!'ks%Q!'Y@36g!sr&L!#jy,FM!xz&!#n3$FM!#e8%!xw$!s3%SFN!xz2!s>%!#n8;h!t6&!'gw-F!#kH%FQ!xg&Q!t7&!xg-!sI%!#n2:6i!s}&R!s}/!'QN%FT!y+&T!y+4!sI&!&]v0!#go$!xT2!s<'!'Xb6!$>0&FU!tL/!#t&%FWQFV!xD0!s?'X!sm3!#Ef$!sj/!&aM$SFZQ!#n-&!$>k%!#n'-6n!wm&!#n'&!'mr%O2Q<GO!'XS1!sB&!#m}/De!w>%D!yg%!w>-p!#s2'!#mw/D!&ah%D!&ah3p!#r^'!#mq2!#qr$Q!'W{31!sT2<Op+07!u+,!sd%!#Z<%F[Q1DQDuQ!&]{-4!#7u-\!{G2!sI%5!sI/]!{<1]!{</!#wS%F^!{<2]!{<8!t'%6!t'/_!sg&`!{1&`!{15_!{15F7!za&7!za56!za5!tF%8!tF/a!zs7!s<'!&][49!sb/!#z/%FcQFb!zh0!s?'d!sb0:!sb/e!sI&fQ!&][`!#qi$QE8Q!#q9,Q!#G2=!#q3'!#p}5Y!#p}$FgO3O3SFh!#GNIp!$?4-!&Bt34!#qB+!#q2$O4O4SFi!#F}B!#p3[!#oEJ!#XP%2Q1DQ4~O2SFjQ>O!+T5$!#o?,SFk!tWC!+?6aFj!+?60Fl!su+!#nF$!#nC]!x{2EGQ!#ms'?5Q!#mP,;M!#EZ%5f4O3Q!#m-Zf0QENfSfLf>!#lX$fdfj!#aW0!s+$!#lR~!#lR~!#lRj97O2SFm!#TQ0Fm!#lR699!#Vf6kO3!#Vc;kO3SFn!#Vc'Fn!#Vc5l!#Vc$nQBz!#Vc+E!+0k+E|!&Ov$!#9t$!$zz3!#3_'>w!#l3,Fo!#3$'!''wD!'&aq!#RvF!&^|'!#`\^!u}2?fQ;IQ@b!#NT+3!&S:%!|JL!'$j2!$5@'a!$V}1SFp!%#p,FpQF=fAfBp+04TO!'=;$!$g?6!s%%!+N],!'0\f!+Ldl!&d6$!$h+,O!&CMb;HQ;IQ;!5kK%f3!{1,!wZM!%fU,!w/%<!w/'!%~I/!#b&8}O2SFq!xv&!~<'q!tU,!~<-=!~<7m!~<>mO3SFr!~<,r!~<6n!~<%pQBy!$hL7p!&;Q%!$KE$SFsO2SFt!%o6$Fu!#Ll%v!$M2&Fw!u9'v!#~y,Fx!#a}6r!t/19!t/$!%p9&Fy!#Op%!#a#$y!$Ze6!s`';!s`1!+>f%F{!#aE2!#c>4!#b~-!#cJ:K!#JW,!tN$!s6$O2Q!$bB'<G!t83!$b2&m!#CO-|!#Do%!uH%|!$[i-!}}+o!sW/}!#FX/!t&'!#djF!#d#B!#Cp4;W!$[lX7pO4SF~!#C^7!#Cd8!#dE+@ZO4O4!$\O/G0O!$\8~!$\8,>Z!$3p%?o!&$>$G1!%xO%!#d@m?pQ:D!#cL^!$Zv]D3!$ZI0!$Yt~!$Yt-@D!#c>1A[!,,{$oQ?h!$YV&D7f9O2SG2Q!$YDi!#bb&fNQ7lO2fN!#bC+!#352N!#35-Q5UO2fDfQ!#bV,!$3-,!#bV~!#bVP!#6j&G3!#bY/!uM,7!#7G$G4!#5_&G!$Fa&!#bG$G!$T$%G6!#T8$!s6&!$Fj,G7Q7N!sN,8!$Uu7!t='8!t=&9!t=+!#cO%G;!#TG$G;!t-&!t+'<Q<gQ!sL+=!#bA2!#8@%SG>!#5{$G>!$GB0G?Q<m!sL,@!$Uv4!ti':!ti&A!ti+!+Jj$!$G\-GCQ<rQ!s?&SGD!#b;/!#99%QFz!sV,EQF{!sE&!t;0<!#9s/G!#b/%GGQ1DQDMQDPQDQQDTQDUQDXQDYQD[QD\QD^Q!$P~$!$Ps$DbQDcQDdQDhQDiQDmQDnQDqQDrQDsQ!$Lg$!$LB$DwQDxQDyQDzQD{QD|QD}QD~QE0QE1Q!$IG]QE3QE4QE5Q!$Hm&!#V&1!#9>G!#V02SQ!#Uz$!$7,4GH!#9WGC|!#8q0!#9T'F~f4Q!$H'H!#Uw~!#Uw-!#9O0>NQ:d!up$?|!#V&3!#7{Y!$0zB>N!&k#1!#:WZUQ!$Fs/EEO8SGI!#96~!#Vq0@eQ!$EC2A\O!$E8%EKO2Q!$D~gGJf0!%+{'f`O2SGK!#W=$`p,1S!#W?%cp+05X!$Dn~!$Dn~!$Dn}9GO2SGL!#WB0GL!#WB7H!#L+6oO3SGM!#L/;!sE$N!#L/'GN!#L/5p!#L/$rQBx!#L/+FuO2SGO!#KS&t!&?l$7@O2SGP!$DnKV!#cu+:PO3SGQ!#4u5R!#4u'!&_\^:@O7SGS!}eZ>\!$UE$GT!sgC!$ECP!&^v+GUO!$E5dGV!w;6?fQ?iQ!$E''@e!#X]T!~''W!#D7-8!%]{$GX!%ZK$8!~-$;!$E#+!$Dz1GY!$DzS!+wH'>xO3SGZ!s='!+x4%G[O3SG\!$EA$G!$EA&G!$EA0G^!yUf@Q@;O7SG!$KrC!$F&QDQ!,U+>@\Q:BO7O7SG`!tGq!$C~B!#<W%[!$E$$Ga!$E$0Gb!$E$=!&QEA!sr&!$E$'Gc!uW%d!}O]>IO7SGe!#?/N@>!'mY&!{$$f!+wJ%!$DU'GgO!$DUqp!$DM$Gh!{e?1of3Q@BO2SGi!$Cv%5Q!$DE&6Q!$D:%Gj!'By0Q;J!$D:$Gk!$3J$Gl!#=^&1sQGk!$Dw$G!#\-$GnQ!$4B$;O2SGo!sh&28f4Q@dO2SGp!#7p+!#>=Q!$DEBGq!#e+$EtQ!$Cw&Q=r!#3C3!$Cy,O=SGr!#3K-!#;j8EO2SGs!#J>%t!#;m+s!uA,O2SGu!#;p'K!#;p6qO3SGv!#;p;!sE$w!#;p+w!#;p5r!#;p$tQBwQ!&<h$ERQES!#T@$1sQ8!+y>%GxQ!0OW%40oSG!&J2&aQ1SQC=O1SGz!&I}$6RO3SG{O2!#697!#66;!'W=';RQ:[O3SG|O!'Va8:SQ;T!$T\&G}!#6A&}!sx44Q!sj<>9!$UH,G~!sj3!s/,~!#=l,H0!%Z\1!$Ufc!$R#F!'N^H!$U,$!-:&'!%ktE!#8DPaQ!$Vs?@Q!$VF$!#9bs!$U`>@\Q!$U3$!tDC!$C8[:a!$C80!sd;!sH,!so:EWQEhO!'S;/!#7LjSH1!|r<!&_d'8!,/P$!,ox&EjQ81O2!'S7&Q84Q!,02$!#kx%H!$U'+:I!#72$H3!sV,f6Q!#7V&7Q!#7K$Q!$DZ$D7!$DP$oQD7Q1pf5!,]&&H!#5\028QFsf7O2SH5!'R?0H5!$RN-!#7u=!#8%[SH6!#DA'!#7~&!$Tt31_!$Ty4!$bN&>!#8,-QA2QGxQG!'3t&!%^D3!#WJ$!#3#+!}|?:fQ71Q;!%@k&!y9;QGx!&+R1H7g041oSH8!#7>'C=Q3=Q!$d<F!$c`O!$a_D!$_PD!$_1D!$^jJ!#AQ$EVQ7T!#AF1!#ACyH!vhAmQEoQEpQE!%bQ&;kQ1V!#@&xH:Q!$\F0!z@&6:g043>SH!0dB,!'|P%!#sN%!%\:$H<!0d2+H!0d2$sg043X!s]+!sU'6AQ3=Q1!0d4&!sd%=!0d7e71Q7T!{SCH<!{S'SH>!0d2&SH!&h~$oQ1sQD>g044:SH@Q1<f0O2SH!%?5%HAQ28QD>Q!,^-$O2p+05jf1g044dSHB!sg'@Q!sb%1O2SHCO2SHD!se$C!se$@!se$SHEO2SH!0oO%!sG2!-:N$O2SHGg045KSHHQHDQHF!sO4Df!&9O$7Q1VO1SHIO2SHJO2g0464SHK!s]$DQ6?p-0QHDO2Q1K!s1%QHDO3eO3Q6=!z1'p!sv0!%tC$Dg046ZQ1p!'Z$$O1i3L1y!z~$!'e@$7SHLQHCQHC!x?&!uh%MQHEQHJg0478SHN!{<,!#C9+8!t=0!s18!sJ$!xM$?!tY%7^!td+8AQ28!td&4O2i3M1m!tf$Mi3N1n!s1$NSHOQD@QD@!tk&D@O!$WF%!s=%O3eQ;2QHIg048e!z~&!tn&j!{+$!tf9g!sv&2jf0O1O!&h]$7!{?&H=O<SHPOBO<O6f0O4QHG!$$,&!#~`$!$$3-!#~lW!,8H%HQQ!#~o'n!#~o-DjO2SHR!~w/SHSQCKQ!#~2%SHT!sQ&F}!#~f671!$1e2HU!#3{0SHV!#~iHK!+,w&SHW!t4&<^!%\m/j!t$3X!$#A-!yL1!#HI3!#I5'!sB,G|!#_&1!$#Q9:\!+iT7@[!#l}-O!%5pw!#l>-!'#|%C!'3r$!,p#+HY!#I&M!'A-%!sw$HYQ7T!'PW+7SHZ!#;jB!#`fP!#WHP!-1iA!,]s$!,}:,!#F~B!vwA3!vST!'B&,SH[O8SH\!#nEe!zz51!#Vl+Q@Vf!,tC&SH]!#Gq$pf1Q28QH]!#8O'Q;LQEYQ!#Fn&f4!$$v$pf5Q?\!#8p$^!#>GQ!#nb/!#F9&!%Zr'8!#:Y%IO2SH_p,1SfGp!1/p%5H!#3m$:!#>e+!$$K~!$$KEJi3O3Hx!%YG$OO2i3P2HxpB013P!#78$O8!&<'&EyQ1oQ!#Vw&Q!#Vr0ExO1g049JSH`Q1]Q9!,Ll$O1SHa!#W+%O!#n$$!#Xk/95O4!#Y>4sO3SHb!#Y>;!sE$c!#Y>'Hc!#Y>5t!#Y>$vQ!&C$$1oQGOQGPO2SHd!y]&!-Py$2SHe!uH8FuO1SHf!#Y<,Hg!#Y<R!#hL+>O3SHhQ!#n\'SHi!sS=9O3SHj!#}G,PO3SHk!#Y39HhQ!sB<!sz,4O3!tL/l!sP&!s/+!su/!#8h'G[!#~T,!sM2j!#[g+!sM5Hi!#91-!#ZD7!#jiD!'Q&D!#ZfV!#ge$7!,_6H!->'$!+nm'!#YHr74!#l+$!-@hF!#ZJS!#k&>@\Q!#jU$!#:0Z\Q!+6dF!um=!#Zf/!sM:GUQGg!#ZDzm!}z<@C!#ZG%En!#Z?,?g!#Yg&!#Z+$5Q!#Yy/7!#:7%?!-q=%H!%/{-8Q1sQHn!-Bu/!'uC'6!sW&oO2SHpf:!#ZN&f<O2SHq!#ZF1f6QG4O2SHr!'<M%!tF&Hr!#hx-!#:p=!#RE[SHs!#ZF8!#k@,!#ZE8!#Z@4HeQHg!#Z@f?|Q71QGf!#QkCe!#Z@2tQ!#Z;,FuQ3=Q!#yUF!#xZO!#x;D!#w<D!#u,D!#tfQ?Q7TO3SHu!#Z>~!#Z>'v!vk@iQGjQGnQ!#sL,QGp!$C;$!#ZF{wQ!#rp0Q!#Wb-G5Q!#WS0G5!#WS'SHx!#WV%Q!#WQ'G:!#T]%y!#VU+G:!#WG%zO2SH{!#WG%!sG1!#WG+|QHHQHyQH{!sJ3!#W2$}O2QHK!sH$y!#W,&y!#W,+yQHy!#W,B!#V^'HMQHzQH}Q!#VN^HOQG:QG:!#To%G:!#Ug'!s=$!#Ug'Q!#To-SH~QH|!#TrkHQQHSQHTQ!#SIIHWQ!#RqO!s/%G!-Oc$!#Ak&I0!sP3!%8Y';V!sP/!#S=>pf1Q!$R`F!#Rqb73Q!$RL'SI1!#RfYI1!#Rf0!#4:B!+'qD!#S,OH[!#4FY!#PWMf0!'kW,I2!#PW/I2!#PW+A]Q@bQ>dQ!#P?hfP!$Qp$!#P2&fS!#P4+!#P/~!#P/R!s+$O!#`-$!#Oz4GuQ1oQ!#MX9GtO1Q!#Ou$6l!'Kd&I3!#Ou>K!#Ou6uO3SI4!#Ou;!sE$5!#Ou'I5!#Ou5ve!&g85O4g049jSI6!t#/2pQ6Y!t&%O2SI7QBdQ2pQI7QBg!s/'i!s/'k!s/'m!s/'o!s/'q!s/'s!s/'uQ2tQI7!#M&+SI8!#M/+SI9O4SI:eQI:Q8<Q6YQ6YQABQ1DO2SI;Q2gO2SI<QI!sB$!s7$p-0f0!sM+p-0f1g04;3SI=!/HC%6\Q1!#ml$!'OR&!&^d$i!&^dS!s?&QFHQ!&a04f!&a0'd!-L3&I>!sN%f<Q!&a,4fO1f<!&a,If1O2!#jX$f!#hv%Q1si3R1kn200113L00012113Q13R!s:%23!s:'L13!,:1$3SI?Q6\!vW%Q6\!vR%Q8bQ51O4Q4hO4SI@!wr$<!sN7pQ1mO4!'i]+SIA!sS=mQ8oO4Q3=O4SIB!sN=bQ5J!tK+C!sN&!sW+!s8+!s`597!t]4D!t5=}Q6b!sS1E!tb@E!tb+F!tP=G!tP4G!sS=EQ5H!v/+H!uV'H!{x$<O1SIIO3SIJO3SIKO3SILO3SIMO3SINO3SIOO3SIPO3SIQO3SIRO3SISO3SITg04<8SIU!{V&40Q3|!/&z%9gg04=CSI!#v$&9!|P$W!#K?f!#v+$!,P1'!#K?;!#x4,5A!'+:3IX!tZ&1!&_V?!#>JV;YQ7!-7Z4!-_E$IY!#>GG!#>A%YQ>L!#}d$;Z!#>G+!#<~?Q!#<Q';eQ2!-7q%1cO2SIZ!5in$I[!#Qq'I[!&Z@$;f!#Qq%!+6A%2sp!+6B0O:SI\Q!#51Cd!#51S_!sH&F8Q!#514a!#51'_!#51'!&ol%f7Q!#514aO1f7!#51ISI^!&bQ$I_!/#/-O2SI`eQ!s&'8<!|;$?QIAQISQ!{R+28!,h6'UO2SIa!$BZ$Ib!w9%!%:B$Q3!+p9-Ic!sR&dQIaO2!s@/!wo$D?!sj$!$#Y'2j!~>+1SIfg04>^SI!#wb&IfO2SIh!|^m6O!|^N!u2+!|c3i!,kj'!ua$j!$jk'!x{%!$jN&!uw%y!sP-k!$jG,Il!,kj'!sB$m!$jH/I!/V{%Ik!$iw0In!,kg'!s\$o!$ix/!s\%sQIk!$im0Ip!,kg'!s\$q!$hx+Ia!$iH-Ir!,kg'!sO$s!sO-kp!,kg-It!sa$D!t:$!&:?&2!&?o&f!&?o3I!$n9$Q!&E&7g!sU5vQ!$n6-Iv!t_&w!vq$!s6,x!%CH0!s>&!&E&>h!t:5!$l}%I!-&>%Iz!w:0Q<gQ!sI&!%QH3!&Cw%I!$}&%I{!%QH4!&D%2!&Dw1j!t]5|!sX%!%Ck0!s<'!&Dq:k!sn5!%e0%I~QI}!%Cw-!s?'J0!sn6l!sn4J1!sU&!,}R%Q!~B'J!$sL,Ic!{^-d!wk&!sN'4!{]-J5!wn$!sA'6!wq0J4!wH%J4!wH0SJ7!wK$!s['8!wN0!s[%sQJ4!{[1J9Q<m!s[,:!{1-d!{Z/J;!v~$!sN'<!sN,J4QIc!sN,=!s_$!s=$!v#%!%Jf&J>!%KP+F_Q!%K>/!%I}$O2QF`!u|/?Q7N!sC'SJ@!%K9/F7O2SJAQ1pQF7!%'E/SJBQ<g!%JK&SJC!%S02!%J%%SJD!v2&D!v22EQ<m!sL,F!%JR+F!v21GQ<r!%J8'JH!sN-fQFe!sN,I!u[$!%J=%JJ!yg&!$,v$!9nb,SJ!,&G$SJL!#34+!&Au$<!%/<$!%Rm+J!%Vr%JN!%Wg47=!sT4O!w60JO!w6'1y!s3'SJP!wA/QQ7N!sA,R!%Wj:7>!t94!%Vh%JTO2SJU!zg$T!wf2VQ<gQ!sO+W!&F|;?!t'4X!sZ&Y!x$&Y!x$2ZQ<mQ!sL+[!&Fy8@!s}4!%S0$SJ]!xM0^Q<rQ!sB+_!%X>77A!ss4!%RE$SJaQJ`!ss,b!w?$!sB'c!sm3B!sm4!,9g$SJeQ1DQ?7Q?8Q?9Q?:Q?;Q?<Q?=Q??Q?@Q?AQ!,4^-!$z&if]QE7O1SJfQ1oQ!,{}'!&C`$Jgfe!sE&hQ1oQGKQ1pf`!sE+i!%E38!s%8!#a+2!,/C'!,{o&!,/L-!&C{&!#{T1N!sH'!,z''=O3SJ!#}R'!,0k,!%s1$O3!#}35:PO3SJk!sR'0!#bf2!,M++RO3SJl!s='!&l5'VQ!,zV5!#bf0SJm!$|z=!$}$0:!s6'|Q1Df:O2SJnf:!%7%,JoO4!sL,!s\+>DO4SJ!/om$!t+5>@!sj/!sv1q!s5/!%8m3!sl0B!sl=r!%#'/3!uX7!uH$9O2SJs!sb1t!s}2?T!#[i$!%9`Y!,w[K!&Hh$gO2SJu!,wB6!,oc$\O2O3Q>N!+bz,SJv!#}SZU!tbG4|O2SJwQ6NQ!&oG'SJx!#g&D!#fU:!%&FJ!+tL$!u}$Ju!&H8$6OO3SJy!&Iw5;[O3SJzQJw!v90{!v9Z!#Kj@!&Mb,5!wx$|!v6+}!saAJ|!vf0O7SJ~!vf~!vf$!$@n3>G!$@n$Ju!$@n&K0!vq6:`O3SK1QJ|O3SK!'h:,!vq~Q1!-ly$9O1O2SK!0BP'K4Q!,yYF!vIb!}0/EBQK3!yb/K!+8AC!t&@!&$;$!&RO'SK6!}l[H!t7BG!$CKn>b!#\,+:`!,y`$K7!#[}MK7!}l$!sl,>b!zQ'!~?$;[!/B$%OO!w5-7SK8O8O8SK9!$1m-!&&/_!$S+$!9{'$Ni3S4__x9pB013Si3T5__x1!',8$T!#s;B!s%4!,ya&f!%A}'Af:O2f6!#RU,1of;Q1pf9!#@3%!%4n+1]Q28f7Q3N!#Z$-!#Ng'f5O2SK:f!-RA-!#G0&f:O2SK!s~$!%Ac%K<!t%/!$&%%9f9!#P5%!s|,6O2SK=f<!s|7;O2SK>f@!sq-f;!sa,7O2SK?f=!sa/!sJ$<Q1t!&,A$K>Q1pf;!$gN&K!#H-$sQ>kQ28f:!#]8$KA!#a3'KA!up1!sN$Q1]f;!:<I$!sB'!s$%!tC%!s+V!#w=<!,z~93S!s+$T!#wa-SKBf0Q1pf!#QB%K!'4E%f!s3$Df:fUf\fcf!13=&7YfVf]fdf?f4f[f3fbf2fip+02\p+07OOE!#cd-!s+$!%8{@Vi3U3H3!$H<$Ui3V2r!#xf$Vi3W2q!s2%Wi3X3H3!&zL$Xi3Y3H3!&zk$Yi3Z3H!,6k%Z!sk'[3H2!#y<$!,z\$W!s+$X!s+$Y!s+$!sQ$!,zz&!s+$\!s+$!%:Z~!%:Z~!%:Z8:!#h$>I^!/KT8O2SKEeQ!s&'!#f$+BQIR!#f$'p,!+^l$D>Q3=Q;2g04@:SK!0Nb&;!|8$G!#du%H!$;4$>SKH!%eM5!#K>%UQ@J!$zPP!%2VD!/S]C!/R9B!#8|%g!$l+'!+p1bKI!ur083Q!/R&$:m!#3D%:l!$85$!+o`MKJ!%ea+p+06a!}c&4Up+06W!/Qd3!y'B!/B81O2SKKeQ!s&&SKL!y%-CQIQQ!#tW2K!#tW$QIVQIWQ!#rn~!#rn7JO2O3SKM!#=oNM!#rndIZ!6Y]$KN!#8W+N!#rdLKO!w]<I_!/@4-O2SKPeQ!s&&SKQ!}X1PQ!wg3OQ!sJ0DQIN!wy+g04AUSKRQ2<O1SKSQ1]QKRQ?WO1QKSO2SKTQ28QF;!#pQ0Ifp,3HISQIhQIiQ<W!&<X'!#et'F!'0m0!&;f%O2QF?!&/$1!'0b5!&;u$pQF@!#ek/Q<g!&;u+!%Y<1!&;2$SK!%j[%KU!&-n4!&;U2FG!&-T2F!sH3KQFJ!#i>-!&:V%!xj$yQ!/#8%Q!#eq%!&9W&!#en'PQ!#en/!,ch&QFQ!uy2!&9:&!#eh-T!uy&!#`}0Q<g!&8j+!,p9-!#?e%<A!#l}4!&8o2FX!un3V!sH3ZQFY!un0!-bE&!un$!'+6&KVQ!&8L'!&7d&!&8L,o!uu&!&8L'!&7W$O2QDeO!&8L2!&7s&LQ1oQHRQ1pQDj!$Ny/!'#@%!&7k%!&8D/o!us%DoQ!&8D5!&7n2F[Q!&8:32!sJ2Dup+073!uy-p!'&U'Q1DQCuQ1DQJ>QJ?QJ@QJBQJCQJEQJFQJGQJHQJIQ!#hi$!#hL$!&4-~!&4-2;RQ!&3_,!$CM9!#_N'!-,}4:YO3SKWQ!-\r+!$CG<!&3kD!#O`:|!%m8^E?!#7|@E>!#WA1!t6C!&40f!&3[,!#V5W!,hZU!:a:=O1O1SKXO2SKYQ!'Jm-!#;VF>b!#RG1KY!#RA%!ttK!:[|41!s;,2!u+@!s$1SKZO2QKY!#SX1[!#SMa!&7^3!+u>$!+TA&!#R5228f5!,Ej'!#PG$3!#Rr2pf4!,dp-6f5O3SK\!#7y%KXQF!/:T+F5!#P10KXQ1]QKZQKX!#Pr$]!#P%G!$H$=f0Q?^!&8u'5f2fYfefk!$Gm-!%`[~!%`[~!%`[]!#FzB!-3`7O2SK^eQ!s&'!#B%+EQIM!$4%,<Q1]Q?W!+ZG$K_QF!2wa+Ifg04BgSK`!#Ai%!#r17!-<|q!-<0~!-<0I7!$>Q$~!#4&N~!#4&17O!#4&%?XQ7OO3O3SKa!#NC/O!&9ak;HQ?0Q?1Q!-;i'2<!&b0$!$iA%!}n22<QK_O2SKb!}fB!$_|=!&:34b!%/L2Kc!&:3,KcQ<1f=fBfCp+04U!-<63!#OEA!,R16O2SKdeQ!s&'!{I,FQIL!#OG3F!#OG~!#OG4!'~A'!yUG;c!#O1hEO2SKe!#O1+e!#O1Mf!#O1?E!#O1/geQ!s&'!w<,GQIK!w<,IbQ!$?p$G6!#bJ%h!#3_,QIg!#3Z%IjQIlQImQInQIoQIpQIqQIrQIsQ!$;A9p!%}c%>!&+I3SKi!&&N9?!%~7/Kj!#OM/Kj!#<%&1y!s3,!$'>'KkQ7N!s>'SKl!&&H?@!t71m!s[&n!#M-$Kn!#P%/SKoQ<gQ!sL+p!#P/2!t%0A!t%1q!s[&r!#PJ%r!$/-0KsQ<mQ!sL+t!&&`<B!s~1!$>~%!$/+,KvQ<rQ!s?&SKw!$;b4!sq'C!sq1x!sq%Kx!sq,y!w7$!s?%SKz!sk7D!xF6{Q1DQJ3QJ5QJ6QJ7QJ8QJ9QJ:QJ;QJ<Q!$9&1!#LRLJNQJQQJRQJVQJWQJZQJ[QJ^QJ_QJbQ!$0s$!$0N~!$0N=QJfQJgQJhQ!$/tO!#Mr+!$/:40O!/&?'!-9,4!sL%!/+E'7O1O2!,O=$KW!#Mk+!#NS&!$/L'!/'Y%MO2SK|!s{4!/+q1X!$/`$K}!$/W+!s/&>!$/`1!$/b,!#Ot1!/+f'!$2F4!u_+>O3SK~!t3,!/,q-!#P#3SL0!$0`K;!$->/;O2f;!$-;,L1O4!sI,!sY+?TO4SL2!$0]9Js!sj/!sv13!st6>D!$/7$!$0j>@!sy=!s50!$0j7Jn!sX15!ss2!t_14Q>B!$e]&!#D,B!$/P\YQ!$-pF!$,ED!$'t~!$'t3Ju!,R[&!$2[$>O2SL6!&3/2!$'`dK4Q!-{gF!$%wD!$+h\L6!#@}GL6!&4aQ!stC7VQ!'XW'!uvD!$'x+K8O8SL!-;33!$$mlpB013S!s+$Ti3\5__x11!s5$\!#IA>!s%;!$$n'4!#@H&Af;!'TV$!#~{,f<Q!$#d0!$$g$6!'=r$L8!#Tm1:!$#b2!#~r&!#VG4Q28f8Q!&BC'!se$=!$#f0!$$I&<O2SL9fA!$$I-:!sW$?f>!sW1L9Q1pf<!+UH'!sR$=f>!,?V&f=!$$]'1sQKAQ!;:Q$mO2SL:!#Fd'L:!uN2A!vB$]f<!%6B$!$$Hi!#WcB!$$NE3\!#MY-SL;f0QKCQ!$$@+!,}p'fNO3fq!$$O$!$$J6ftfpp+02\OG!#I>-!s+$!$$IApB213!s2$3!s2%W!s+$X!s+$Yp!$#y,p!$#r~!$#r~!$#r~!$#r0!,^67O2SL<eQ!s&'!#M8+HQIJ!$#r3G5!$#r$QKFQKGQ!$#S=!,s9+U!#@M+SL=!%Grq!,qWD!,pfB!%9I$!$#[bL>p!%Bl1!,pQ$@!8f|%Q@D!$#[SL?!$#[+!|l&<!#W6$!$#UP!,M;2O2SL@eQ!s&&SLA!xd1IQLAQ@z!s8%!,Ls<g04DBSLB!#SI&^Q!$v]%@QITO3SLCO3SLDeQLDQ6?Q6C!$vq$LEQLC!#6>$LEg04EHSLFQ2Cg04FOSLGQ39Q9MO1SLHQ6RQ2pQ2nQ2v!s/&!s852vQ2tQ2n!#GD&I!s,%JQ2pQ1?QABO1Q:1QABQ8f!#Hn$!s<2!0S{'LK!sD6v!sZ8x!s<1!s`79@!s`79C!s`FN!#Ih$!s<&!$r'4O3SLLg04GbSLMQ2_QADQBYQ3!1Ia$!$t-K`!sH&F!%%a17p+06b!$t-'`!$t-&LN!sN%f!$t^1@!sV&f8!$t-<O2QI9O5O7Q!y,%OdQLOg04HnSLPp,2fxQ2CQLGQLHQLJQLL!uJ&I9p+06f!uLN!+d/&<0!uL6c!uL+a!uL+Q!uL&9!uL6cO1f9!uL=SLRQ8C!$vU$Q2_!1P,%dQ2ag04J9SLSQ8eQ2bO1SLTQ2p!yR$I!$u:%!s4+!$u@'LU!s<'b!sE,4cO1SLV!s7-dO1SLW!s7-eO1SLX!s7-fO1SLY!s7-gO1SLZ!s7-hO1SL[!s7,6UO1SL\!s7&9F!s@,8KO1SL]!s7-LO1SL^!s7'cg04KBSL_Q1z!zy%!17c%3!uJ%`O2SLa!sT'|!sn-O!u|,cQ!sf%!|}$!sY%!uy-8Q!vN/8R!s40S!s40T!s40U!s40V!s4+A?!s=-X!sK0Y!s40Z!s40[!s40\!s40]!s40^!s40_O1Q2t!~'%3!s$CSLc!sGAQ2pg04LJSLdg04MPSLe!13&+La!,RM$LdQLe!1:c+Lb!,RM$Ld!#5}&fQLHQ!+q\$!+sQ'!+s@'!+s/'!+rv'!+re'!+rT'!+rC'BWQ!+rL13:QAU!tV%!s=0!#e#%!sB8=!s=84c!s=9d!s=9e!s=9f!s=9g!s=9h!s=86U!s=88J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9!v2:V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=%!+zO4!s$cSLg!t;$cQ93!s/&Bf!s8'5!s/'9!s/'=!s/'H!s/'K!sS4KQ2tQBc!~D'h!s,%i!tB,Q!%DW'BcO2SLjQ!+t9$!sc%95O4SLkQ2pQ!s@0H!s@&l!s@4=!s@$!s=49!s=93!s=&tQLj!#J-$m!tg+Lh!tj&I<QABO2SLnQ6\!s4%QIHQ9NO4SLo!sz$!s@/G!1BA,Lp!sE4FQ9CO4SLq!s@4EQ9@!tr&!s=/D!sv,!sB4CQ8x!s=6BQ8v!s=6A!sp>@Q8f!v$&n!%H%,Lr!wq,O9SLsQA0!#IQ&?Q6Yg04NVSLtQ6C!,kU$2SLuQ6\Q!s9,Q!s[$O4SLv!#H5%ug04O_SLw!#BB+6R!#BE%!#Do4LR!#C3%SLxQ!,ld&8QLvO3dQ6Sg04P`SLyQ16f0O1Q16f!8Q>&KQ16f2O1!,IJ$!#Z,%H@!,Ii$!s/%!%=`$L!,I,%!sI,!%Qw$!s/$0O!,qy&6f3O1!sA$!#qH&L{QL!-Q;$6f4O1!t$$!sB&g04Q!5<<&3!,Gw8i3]2b!%Oy$]i3^2b!#]z$^!s+$NSL|Q!uM4L{pB113]!s+$^!s+$NSL}f0Q1<Q2`Q1SQ2_O1SL~!&27&_!#[b&!%|@$Q2`!uO$Q1<QL~O2O3d!&94%ISM0!;`{&f2Q7GQLEQLC!s+$!#Mk&!%>Y$g!%>YSb!sH&F!1Xn6!2jU$!sM&!#G'$M!,mV&:Q!#G'4dO1f:!%>YJM2f0O3i3_1l!vu$_f1QLF!z77xO7f0O6ON!1q:+1og04QbSM3QM2g04RgSM4QLsO1SM5!yj%oQ2mQ!%Te$!;cT$4SkSM6g04U3QADg04V;O2SM7QM!3-]%vO3SM!0w<'L!,Q[%M9!,rZ%!9$45!tV%W>SM:!%Si%eQM2QLsO4!1ry:!9'#%6!9'#&!s@%!1z;$9z!uD%XBSM;!uD&<O2O1g04YDSM=QM2!sb$g04ZKSM>!sJ&?O!2{>$O!1nq%pB!1ng$!vN/QM3!y;&h!y;Tc!y;'D!y;6e!y;+c!y;+@!y;&;!y;6eO1f;!y;LAQ!x>0!we+!w\+j!w\8Q!wW+fQMA!wW@h!wW&f!wW:AQ!wJ%QM=QMA!sy&!w89!1xrO!9x7%6!9x7$SMB!1xuZif0Q7]Q!1xk$gQ!1xf-g!wb+e!,9g$MCQ!1xa4gO1QMCO3SM!40>,O!1xd4gO1f=!1wQ5!s>$O3SME!se3!1wS@!9yf[6l!}P%F!xf1!#j&+!2@w3!{i2j!{iTe!sH&<!%M%&M!sd&f=!s7'E!{9JG!{9=!uH3!{00hQMG!{05MB!zq5G!zq/G!sb&!zq3!v/0k!v/T!#Y`%QFL!~r6h!z6+f!~r+!%_=%f>!~r6hO1f>!~rLIQM5f1!v_5!y5+m!y5%J!vk>iQMI!~u@!9-d%6!9-d$SMK!w,+1!w,'I!w,/I!s|&!w,1!~pP!:$k%6!:$k$SML!~p$SMM!~sVm!~s/k!~s0k!wc+i!~s&N!~s6kO1QMNO3SMO!~43SMP!~v0kO1fA!~v6!s>$O3SMQ!~vQ!:&H[70!xg%R!~v5SMS!~y:!{j+m!{jT!s1&QFR!{j6j!w,+h!{j+T!{j&@!{j6jO1f@!,I`JM5!+%2&!{g/1Lf6!ux%UQ!u{3!{d0l!ui&n!uiTi!sH&<?!s/&M!-2x%f!#Do&MQ!}}JV!#4{5L!|t+!-2x&MV!|t/V!u4%!|t3!u~57!u~%W!y/&!9VT$MX!v2>m!v2&o!v2Tj!xu'U!xu6l!xu+j!xu+!1z@%fB!xu6lO1fB!#5aKZ!#4r?!90L%6!90L$SM[!v|+5!v|'Z!v|/Z!sS%!v|0!#4pN7!:3G%7!<0<%M\!#4p%]!#4pT71!#4p-o!#4p/o!vr+m!#4p%^!#4p5oO1QM^O3SM_!#4p4`!#4p/oO1fE!#4p5!s>$O3SMa!#4pO7!:4|[74!zg%b!#4p6c!#4p9!{a29!si%d!sx&3!#GG@70!{^%72!{^Tm!~j'G!~Y'!%h7%fE!s7'a!{-Je!~j6\!zl+8!zl'e!zl/e!u4%!zl1!uP/1!uP&3!uPTn!sH&De!~0570!z<+n!~0+!#AD%fF!~0570O1fF!~0Lg!~0?7!90-%7!90-$SMh!vB+9!vB'g!vB/g!sS%!vB-!~-P!:;9%7!:;9$SMi!~-&j!~-V5!~--73!~-/73!vp'7!2YE%Mk!~-5!sL$MkO3SMl!~-5m!~-/73O1fI!~-5!s>%O3SMn!~-Q!:<n[7!:<n9SMo!#?u:!z|'!#?}%75!z|S7!#zn&Do!z|62!w2+0!z|&!zy&H!zy62O1fH!#?zJ!}x5i!z\+<Q!-KN,76!uIT!#\d%Q<!-KN&Ml!u,&I!s7'n!|oJp!|-/pp!{D$!|-0!{q9!9/L%7!9/L$SMq!uR+!-\5$bO1SMrg04[NSMsQMs!sS%1SQCsO1g04\PSMtQ3=Q28g04]MSMu!2i&+!wb%4!wb+2!#3`'v!$=B13!$1#%!$Uo+J!$Uo-O1SMwQ!t7'Q!t20@!t2&fJO3SMx!t#4!uw%SMy!&@\+!x</!uh2!x<+7!x<T2!z_'u!x''v!x<&J!s7'x!x<JzQLT!x<+z!w:%Lf!x<D8!x<&6!sN$!uO+>QMrQ!x++6!w1+!,>}%3!%n[2O1!w1:!x=$5!x=+3!x=&!x:DK!x:3{!x:?5O1fK!s|6!ur%!#3z$ef0O1QMyQL|Q!#h]'cQMr!#hU&b!#hU2c!#hU'MrO!#hU0|!#?L&M!sP$bQ!<^P%<!sm$dO3QMrO3SM}!2_+%MrQ1=!wJ;!:JP%7!:JP$SM~!wM+@f0!wL,!1V8275!wL-SN0!%s+$N1!wRA7!wR+5!#9Y$N2O3SN!wXEM!wX2N4!wX?7O1fM!wX>012Bf1Q2cf0O6!v7;!3\Y%77!z[1?!w~$!v5'7Q1SQCt!ulA6!ul+4!#3W&N5!uiDL!ui36!ui?6O1fL!ui<!$me%AkQ!-Iz2KO!,jz0AJ!$Ch/!$n<=!$C#9!,j}J!%>b';]!'0S3!$BlEDSN!-6b&!,k0-1c!&T=2!$BI&DSN8!,k00L!uq2!sk%1d!sk,SN9!vz$!#BCR;!|g$!y[$O<g04^USN:!shC!#7E$!4sy7p+07<!t#,!}>08Q2O!%}A0N;g04_lSN<!z4&8!|z&!z]::O1QN=O3SN>!yU/SN?Q28QN>!s9/@f0!$tI+!y66!-u$P!%IA%!/0Q'vO!/0Q$!%am$NA!-u32:`Q9cO3!-u]+7!%oT$!$Z{&!$I:DSNB!u0&1!$V;+Q!;-&$O!'@9%!%Wo&9tQ!1kz$28f!#C+%2!#Dt%!$I6'SNC!29A'7:O!-uT/!t1&N;!~6,g04aFSNDQN<!vn%E!t1&N=!t&%!/5^%Q7;Q!2zM%!y^%0!t%3!$rA&N!0,c%N=g04bXSNF!t&&O2e!2wf+N!-73$SNG!uq,!$o@%!xw-;!#4V'9!yH&HO3SNI!xo/!-/Q$!-ub3NGO2!t7$?!sF$g04ckSNK!yT0O!%yU,N!+S?&!sY$1{!ur$OH!|wS<!#7,%;Q1SQN;!#7,'N?O2SNLO3g04e<SNM!|F%N<!#Kf$g04fXSNN!s<'O2QN=Q7aQN@O1O4O3O<Q!}gd=!tj&<!#<$29!}h3!#944NI!#7o0SNOO3SNPQ!u@%;!u@+Q!u;%;!u;&H!u;$J!u;%SNQ!#9H0Q!tG$!$uW&NRg04h0SNSfQ!#9J8;O1fQO3SNT!~v1U!~v$!1%s-NV!~vj@nQ7VQ@m!~1N!~-0@pQ@o!}Y1f0!,6H$!}S9!$ye-NDQNSO1O2!}K%fQ!}J&SN!&H[&!2`#1fSfVp+04o!-{A0!}T+f!+];$fQQNF!t%&O2SNX!}P/V!}P&Y!}P:!wP$<O1!<ML$!w8'!}<:Y!|a&U!+ho$NK!wm0!}70V!}7,U!}7]=QMsQNP!}5$RO1SNZ!}8'UO2O3QNMQNQQNS!zl+!s5%O2fQ!zi$V!|~'p!#E:$!:C}C7=O8g04iJSN[!}WT!:aF+Q!;#='p+07>!}V0;!#<@4\!#Ce>=!#65';!#K#5SN]O2SN^f0!${m-!$\'/!,7m~!,7m7!'q1PN!'hR&!%7}_B012GSN_!uv6!,7=$!'q-'!#=&'3!2&v$N`!,CQ'!$j@9!%7q=!s+$GSNa!,hv'=!,7L$Nb!,7L47=p+051p+05Mp+073!%7o0Q7GQ2g!xv$gQ!&rh'!yN+<!yN5c!'D#'!#Ek%013N!xv2!y#7!'Rz~!'Rz~!'Rz&NA!&we$NdQ!&we~!&we%Ne!vk@!'R}3!yw+4!yw&ff5!#C~&!&wvzNg!,Ie-=O2SNh!'lR1!zH44ip+04m!zR'73!+y>-!#Kw'N\!%lI$N!+o>$eQ3_Q1@QN^O2SNjg04jcSNkQ3=Q!#48$lO6!{//g04l3SNm!;ENF!#60$O8SNnQ!{B,3!{=%g04m<SNoQ6!57A&3GQ1]!sd%O2O4SNpQ2pQ6Z!sH+p,!:=P&!s>1!:0}1!sC3<!sC?!9r'/!sC32p!3qp'!sC5!9]q/!sC3!9[b+aO4Q2tQ6Z!#^T0SNqO3SNr!wV%g04nKSN!/X/$42QNq!s>%!%5A8!/X5q!#8O-!}b@!'G%$x!}T-!}PYSNt!#7z8!2CU,N`!2CK'O2!|_MSNuf0QNb!'ES-!4#K&!{|'!/\D7N\O2SNveQNv!/\K~!/\K+!/\+J!#5j$!/[OfNw!w<7U!#5<22!#R9$3!#59/!/[@QNxf0QNh!#;v;!wL6QNiQ@HO2SNyeQNyeO7O5QNmQNn!#4a%3eQNjQNlO6!wf9!#Jb2!'48E!+3|C!&}n-!|%E!#Vz%!/`f%Nz!wyf{!u\3!+3;$!|7&f!wm$!w`Q|!%Qd$68!#GO%bQ3ap+02!wb%!+`G1E!=4]B!#Qk%>Q!|Q%1QN^O3O8Q!#H<i!t,&?!t,$c!#de@>!#G~'<!#W5%}O3SN~!#H+/O0O2O3S!sQ$!#RI,T!#RI/O2!#di>>O1fT!#I'1O3O2SO4!#I'=!+;tO!zWQ!#I'f!/Ti'!#I'eO5!uv6!+;31!wD$f3QNf!#i$&!#HyZO6!+;B-V!+;B$O7!#Sw$!<s#$Yp+052p+05N!#HpH!y,'U!y,18!#Hm6SO9!#HpD!'AW~!'AW~!'AW+n!#Hp$O:!#Hp~!#Hp&O;!vk@!'AW6!-9^$Tf5!wy/!#Hm{O<!+614!#Za$VO2SO=!z<3!5kC$n!zF$!#Hd7O2!#Hd$O!&a7$SO?!#Hg&O4O2SO@Q!#Hb$!#3o$A!#Hb0!#;m%!z^,!#H1%SOBQNoQNpQNr!t0%Q!#E9/!s9%!#<;7L=!#<6~!#<6A!#4;/!#<$YOC!#<$?Q28f2QN`!~:+D!#<4OOE!xn%!#3n6!#E68O!xL$FeQOFe!w9g_!w9k!~0%!%:>+!w9^G!}`6?!=K^%QO!%:?,!w0OH!w0&=!w0FQO>!#Dr$OIeQOI!#Dr-!|o%3SOJeQO@Q!|Q$!#e{$N{Q!#AK;>!t66!#AKGQ!/hI$O2O1SOKQO4O3O8g04oYSOL!$<yLD!$#;%B!$#;%!$abW7C!$<s-A!$<s/A!#Ak'?!#Ak$OM!$<s5AO1QOMO3SO!0tL,!$ab47AO1fW!$<p5!s>$O!3Z4P7E!$<m[F!$<m8O!$<j3fHQOL!wKD!4LC%7A!$'`0IQ!=Ux+OO!w_XB!w_/@!w_0@!w_+>!w_&P!w_6@O1QOPO!3_~?7@O1fV!w\6!s>$!w\S!4M}S1LfKf1O2SOQ!we&!4N-C!$/V+@!#uc2=!#ucD!v>/?!vd+=!vd&RO3SOS!#v,0O3SOT!}e$8O1SOU!#It>?O1fUO3SOV!sj5WQA2!y[;B!y[&@!y[1HQ2cQOW!$0F'!yYTAQOW!yZ,?!yZ0?O1QOR!xh&O!1zh-OXO1SOY!#?B$Z!yD0!uW$!sZ'!1x{,O1SO[!sW%\O<SO!$U4$!#q7@QOWO8SO^!ya9C!ya'SO_Q2iQ!=]9&!xm,F!xm3C!#jR3O`!xpAE!xp+C!xp&aO3SOb!#N}0cO2SOdO3SOe!$5o3[!#I{0fO1SOg!y9?EO1f[!#P/2hO2SOiO3!=_d6!|V;SOj!|Y3J!|Y%k!|Y&D!|Y5SOlO2SOmO2SOnO2f8QA2QO]QOng0503SOo!yvUNM!$#0%?!$#02?!$#0$ORQ!yd$3SOp!#we/!s5$O2SOqfUQ!yV$3SOrQO\f3Q6?Q1CQO\O!$?q$CQ7]Q!zK-QOZ!zI$!z4%QO\O3!%a/$CQ!sh$O3eO?!uS$^QOmf0!s1$jQOl!z%,!yn'g051ISOsQ2CQOe!wI%QOfQOiQ!s;$!z&$!s='`QOdf!0bY3!&BA2>Q!+j25!#CG'!/?,D!#G,@!&s4$w!$:K+!0`6J!3eM-!/?FQSOt!#CC,sQAm!++y$3!/GNCSOu!$$s,!0^g$59!$$s0SOv!#S,7!t>'!w'->yQ>z!+5q9!%pw&2Q@[O4f1QC}O4!w2`NzQ!-g:-!w#C!'ygS!$:6F!&Mm$ZO2SOw!0C?$OxQ!+fY-!'zR?!#IU@!so%!#}&'!%m}E!#V:l!vz%!#V+b!09v;!s+$PSOy!yj?1sQ28f!$s&$Ozf2!'z;'5Q!-Bc$1mO2SO!'nO$!-'M$?\!'z3+!#Ve,!+5=%!#VMU!09p;!s+$PSO|!#VM3!#7?$2spQ2jf6O1f!3lr$!$#T$5!|o%!#VG5f5Q2jf4!#9j$}!#VJ%~eSP!$6-&N_Q!$$k,E!-jc/!#kp,E!t0$p!5lb%7;!$$hOD!#=<3P1!#^y'SP!$$k4QNeQ!#{80EO2!#{5>E!v%2!tr%!#YO7`!#YO$P3!#{5/OdO2SP4!#YL&cO2SP5!#YL1!1-9'6Q2jf5!u3%6QP!+%5%P!&It$!$'+2!z;1!#9/3>9Q;U!&TJ:>Q;X!'p<E!s+$@Z!-%f35!&&;$P7O4!2o'I!}tFOw!#5pI!#:pEO!#:pU!17r]!tB'7xO3SP8!s-$Q!1\Y-!slG;C!-R6'P8!#75+!#<vB!&GQVu!t30!,FA_4Q@!&%;-!vcW!#7c%!$MP3;[!$MP$;C!$MP&P9!vnNP9!+]^+!&T~+O!&#[fDSP:!}861sQOzf4O2SP;Q1s!1^Q$1c!/zn%P!0Ur,Ho!+gh$!&Ie%>fQH!+f5%oQ!+3a'7!+3a$P=O2SP>f8!sE%B?Q1pf6!1:U35f6O2SP?!#5w'f7!#|N$8!#5r'@O!%}T&P!+YZ$f5O!%}3F!#9`<!-,D%SPA!&ru,!#69&!#9G,f3p+02D!#6A,;!#6A/!u<%O}QO`!#5J%3!tj%eQP4QP5O6O=QOvQ!#9T'O5Q!#qF0]!#qF$PB!#DJ$]p,1Sf`!#9S+!#qFP\!#NI/PC!#9K,D!#qI-PE!t^';Q!#kq<]O2SPF!tg4!#<PAQOf!#9H%!1Wp%PH!#9K'iO2SPI!#9K&hO2SPJ!#9K7P6QP!-wn%PD!#9=-SPK!#9@K!&>V&!&>?':SQ:!&^e$!&fz;G\!#9VO!&:H+!,sy23QP7!'D8G!#3iDJu!#9XlJu!#MJU!&ho;!t?@!+Uv%!&6}L!#:hbJu!#:h%L!#:h+!3+MH!1R1$PL!#:]~!#:]&L!#:]7!#9wh;[!+]',v!zy$?|O3SP!&~%NPM!#9w~N!}o6P;QP<Q!+x~,!&7J%!#9n'P=!#9n2P=!#9n38!1M?&9!sa+!#9M&f7Q1Tf8!#5t0O!#9M+O!#9MqP!#UE,!=k6$!#9J-f`!#9L+!#9G;f!#5T%G!td%SPQeQPIQPJO6O=i3`3Ha!#5i$`i3a3Ha!%_2$ai3b3Hc!'@$$bi3c2v!s2%ci3d2w!s2%di3e2a!s2%e!#_#$fBf1g052Wf1Q2uQ2uQ6Sf0O5O2i3f2Hr!sR$f!x2$4SPR!+/4-i3g4HAF!'9U$gi3h4HAF!'8|$h!s:'i4HDI!sH%ii3j4HDI!sH%j!s:'k3HB!s9%ki3l3HB!sT%li3m3Hms!s3$!&7$$Ii3n4__rc!s:$!+mF$mi3o4Hinv!s4$o!1J\&1!2-i;p3Hf!uK%p!sSEq2HR!sR$q!sRC!s+$6!1L'6127000i3r1e!u-$ri3s5Hacc!uQ%si3t4Hac!uK%ti3u4Hsok!s4$ui3v3Hfb!s3$vi3w3Hv!s3%wi3x5Hpin!sk%xi3y4Hsc!vf%yi3z4Hsc!vg%zi3{3Ed!t-%{i3|2!s2&|i3}4Hfdd!s4$}i3~3CF!s3%~i403H!sN%40i415Hnea!vU$41!%e|$!4T7$h!/cW/RQ7j!4dI&PO2SPSO2SPTO2SPUQ1pQPT!2+&$PVg053bSPWQ7jQP!1MRF!1LqD!0%sD!1K+-!/yXXPX!/|[-7b!&hH,7b!/xi$J!/|G6Q!'{2`!04u$!/J+-YO1O3SP!+&v+!u?9Q!/RZ$!wN%Z!'{>1P[O4g054CSP\!wN&64QP!3Mt%!wK7!$yjD!#9[@!4K=-5O2SP]!u6&SP!-{0I!si%!#;0$PYQ>p!2V@-!x<@!yn$pf0!tH&_Q!0}9$T!um%!#8M/12?f0Q7bp+06KO!0i~0!#t9%PUQPVO!4cc$DQ7m!t+$!tp$!$gY$5Rf0!w=&`!&{?%{O2Q7f!$gN'!1?e%RQ7m!sO&a!sk5Q7b!sC&b!sl-28Q4nf0O2SPc!sv228QPa!1Qg$Pd!sv+f0!sZ%QPb!#oz$!3YC,!xUB!#B`E3Q;DO3SPe!$xs+;D!/&H$P!+XwB!wb-!sy$28!1Sv%Q!uQ%!wR&5RQ86!v$&g!&mj0Q1yQP!'n@$Q9j!s1%!#n`3!uW2!06HE!,N[D!4T4C!~2C71QPe!#B|GPeQ6NQ!3b[,!#4kQ!#BV+!2os+!{Z%Q!4Sy,!$7_$!yR%hO2Q1pQPh!';g/!#A?9!--'-Pg!4SW83O6Q7dQ7m!#8h%ig054oSPj!s9%!#5}i!4qy+P!0A$E!#:S$!t]$k!#5r2l!4q:$!'uN+6V!':e%!-S{0Pmf7O6!}m3P!~2%!}j3QPiO2O3!#3<&b!{^,P`Q7dQ86!t]&n!~52P!sQ/g!$st3PbO2Q7eQPj!4fZ$Q!u56W!u59of8O!'yp,Po!u/%7e!tu+Pg!yP,?eO2SPp!tK&!#>7-86!3P&$P!/eH%Pq!}}&W!sA%!xO&!#</0?`!#</,?`f:p+04M!#</z;_!#;tH4p!+813PrO4QP\!uA&4nQPr!#;l^!#;4V;_Q;D!#;4O!#;&,!u'$!#;&5?`p+06N!#;&5PnQPj!zO%!yd+!#3-&P!&y]%Pn!s|&Q7i!{G&7dQ88!}4%2SPs!4jl7PsO3SP!4C]%Pt!#OY%f>!sH,!sr+?`!sr&O3SP!2NR&!4_:;!s]+;N!s]-v!#4?$O!4`p<\Q!1$C,QPu!uI$3!4`p0[O1QPu!4`p&M!tC6!',x'[!$~[,!~Z$!tZ,w!u9L?v!s]-x!1^_&!u93!v{2!ty%\O1QPwO3SPy!w&&y!09z&PvQ1DQ!4a9,PxO3!1/@&!0zw&`!06kl!06I'!%P~&!tv/_!4`L@!%K_0PzO3SP{Q!4]@+!0{$'!0{:'!0{L'!4ZX,2vQ8zQ8}Q8~O4SP|Q!0|;2!4V?-hQ8}!#7$%}Q!4]`2!'B`11Q!6gw5P~!s,$Q!$Wp$5TO2SQ1!05n'Q2!4Uz$Q!0~t&8HQ!sE%!&H/&!&;V+Q4!uU3!tx%P}QQ!>{G&!t<'5O3SQ6!t&&7!t&,!sR%!t&'9@O4SQ8Q9UO3SQ9O3SQ:O3SQ;O3SQ<O3SQ=O3SQ>O3SQ?O3SQ@O3SQAO3SQBO3SQC!1_4+`!4VK2V!#FM&[Q9bQ9fQ9iQ!4SU19pQ!4Nk-oO2SQD!{50!1YiCa!$97%!+N8'!0<%\!0;t4!%SJ&!z`/`!4M}%Q!&#qIQ!3^d%QG!+Mt-!1-X8QF!4Mi'pB!1-X3`QPz!4Mc/P{Q8qQQB!1G:+`!ug$3NQ;}p+03l!w-&!0t94o!%GD0SQHQ!4IG&Q:GQ!4AP&!4AD4Kp+04S!4AD1Q!1kY%Q:iQ!4702_!s`'Sp+06U!470N!xJ-QF!470NQF!470/QJ!vn>q!vn1sQQA!470/Pz!&b3,QKQQK!470/!sk%sO4eSQL!sn-wQQ@Q!47'=B]O2O2SQMQ;}!1>G+:yQ!43T&!vV$O!43T;QM!$RQ$;!=lV$!43T7B!#ab$QN!43TCc!43T/QO!vp1LN!1;x>aQQNQ3=QB6QB6f!#Et&B!|A$!sm%I]!#Et3B!-=s%B6!1;d'!s1$!u~&;8Q;;f0QLNp+06TO!4-j6Gz!18qH!y\2!4-EGQF!4-E>!xb%w!yO1yQQ?!#5d/!4-E0fQ!4%ZB!tv'QG!4%ZDQF!4%Z>!tn%y!tn0P|QQ>!#Rb21DQ!-]vO!#pD@D!$+[/SQP!#S5B!-Yfl!tJ%!#n^+!$jDX!#nI/sQ4!,69$!-Ym'4nf3O!$pFM!#CR,!#D6'`!#D61SQQQF9f;fA!#6V5Q1s!#40&~O2!s1'}O2!x\5P|!x\096QQ=!|Z'dQ!3rG1_!#7C&1^!#7?,!tI1:!1M;,Pz!#:a%R!3rG-Pz!/>_$QS!$&w$QTO!#pP&QS!,x/$QU!s4$R!3rG6!u,$!3rG-P{QQ3QQ<!2aFG!'D7$5RQ<1!#[I$QVQQ0O2SQW!'BU$QX!-8'$!2a3,28QQX!,:p%O2!3p`C5RQ<9!t'&Y!t'&!/<m$SQ[!t'&!2a\+28QQ[!t'0!3or?5RQ<A!t'&\!t'&]!t'&^!t'&!2b,+28QQ^!t'0!3o%?5RQ<I!t'&_!t'&!+Ke$SQa!t'&!2bV+28QQa!t'0!3n8?5RQ<Q!t'&b!t'&!+-J%Qd!t'&!'rr%!3kQ$Qd!t'0!3mG?5RQ<_!t'&e!t'&f!t'&g!t'%N1!y}+N0!y}&h!t6$g!t60!2d?&!s|&p!#Wj$Q0O!3e'%!3k~-5RQ<u!tE&i!tE&!'M~'AQ5RQQj!31\&1y!s3,!$Ua&Q7N!s;'Q!3kV45RQ<w!tM,SQ!3il%Q!26>%Ql!su&!ss&<gQ!sI&Q!3j~45RQ1yQ!+XN&Qm!s~/n!s~&!'qT%Q!'qT3Q!sI&!3jg25RQJP!uv&p!ss&!3jJ3Q<rQQ!3jE85RQJT!sf&r!sf&s!sP%Qs!sf+5RQ!s<'!s`0Y!wa3!/'Y%y!+V|'Q!#nm$!0,Y+PS!tg$SQuO1SQv!s<&Ja!wz&PS!t#$a!s\$!wz%!s3+!wz/!s;&QPZ!wz0Je!uB&w!wg&!x+%!wg/!sI&Q1p!tZ&2SQ!1%t$!s7%yQ1yQ!3hR%SQy!sv&!3jF%Qz!w_5!sI%QQu!w_,=;!t2&!wI0!s<'!sP+1yQ=?!s:%=?!w3/!s<'!sJ&C!s4+!v{%!+_g$G!$^t,Q{!#WB$!t-%v!t-,!sQ%H!sQ/!-gK$SQ}!w90Q}!w9-!s3+!|50}!w98!t3+!%bm-Q~!t3%R!#pE%R!~Y$pQR1!wV4!sI&Q!wK5!2h{%SR!uN%SR3!wK%R3!wK4!sI&!wK0?F!wK7!s<'!wK/?H!s:%?H!wK/!s<'!sJ&J!wK,!2nrM!3aV+!+$y&=Z!w>&1{Q=\O2Q=[!w-1!3aI%!+$q/=^!v^%=^!#l0/Q<gQ!3aU%!2jK8!5@u,SR4!vm&!#<F%R5!ve5!sI%!/3n5!5?~,SR!/4<%!vw1R!/4R2!tS+!2M<,SR!+ii$QR7!w1/!s<'!s\/!#_^3!+h$1\!#ix6!+gz5!1K#%R!3r}-R!3r}0R!3rU$!{b%!s3+!wZ/!s;&!+gt;!42y%R:!t3/;!w6&<!{b&<!x&4!sI&!+gn;!0l{%R!3sk-R!2Xj%R?!x5&?!x55>!x55!sz+`!vV2SR!/@z7R!/@z=7!/I=%R!3tI-R!3s~%RB!xH0B!xH/!sg+!44V%RC!x-3!+/K&7!/HW$!0/v/d!w{&!0/v'!/Gy$!w}$!s5/!x#-!s=,Q!3rE4!/Ga%RD!wf&!2y'&!wf+!sK,Q!3r:4!44v%R!#Cr%REQ!+/w5!sK%!/A=2!/H6$Q!+0%3g!sT2!t7%!/GT$!s0$!vx-!s@,!sP,i!s6+!|7$fT!#t`+SRF!|&/fU!#xh$RG!{o1G!{o/G!{o2SRH!{r$!2wg%RI!{u5fV!s~&J!sJ&!0|O%RK!{b0SRL!{e$!sL'M!{h5fW!sp&!0>a%R!$=<%R!3vB0SRP!{X$!sL'Q!{[2fX!sm&R!{K3SRS!{N$!0>o%RT!{Q2f!5c9$SR!3so%RU!s`,V!vK$!3tS%RW!sZ,Z!w8/XQ!+4=g?QQ?RQ=|Q=~feQ!04<-!#=G%PZeSRYO1SRZQ!+o;,!sD%SR[fmQ!sE%!+&?&1tfhO2SR]Q1pfh!sO+^fu!3mv1pO2SR_Q1pfp!#Gk'Q!$nY1!us$!s%=!$Mp1!'f6%OO!'dl3K|!'gM'!3l$-4!tR$`!'gl/!sY%!'gZ'|!#4-$aQ>1!si81NQ2!$R[$RbQ>2O3SRc!$P%2!+7K+!s_22!s_%d!3kt-Rb!$PM'!#gd/!$PY6!ug&N!ug+!'h}'!sr&`Q>=!u,2R`!uA$SRe!s=&!t~,!'j_&!'h5'!sX&d!3oA-Rb!+rr$Rf!tq:!$R0A!'eg%q!+qZ'Jtf5!'eG%!3l}G!s\&of6!sS,!2[m0O!09e~2!s2$_O2SR!4|G'R!+Q4ARgQ6NQP!4TyL!u,;!0:4UPY!0:42Ri!#^|H!+gE$!$bS-PYQ>JO3QRg!3jlM!w2c4vO2SRj!w2+k!w2BjQ6NQ!3oGd!3nYP>J!$2l%Q0O2SRlO3SR!2&E,>QQRj!3n@{>U!3'-CY!'hhc!#dz$!3ki+Rn!suC!3l3[>X!'lkG!sd;!28q;?O6!u{b!+o/$!$Dz+R!&@F+!3hl4!$Wma!'kC;!#he%B!$|w3!#<#L1oQ!?~5&!#=~%Qu!0AL+Rp!#@:$f8!#Tt'f9!3f,$!#DS'1oQ!+lR'!#=S$!3hj-;!#ZU$!#^i&f4O2!'k`/!$~:$>Q1sQL8!#`-%!#>X%7tf6O2f!?|P%sQ4n!$lK$!t_$<f!6ta%1!3$]+;O2!3h>$!$ZD,=!$ZD&!1Dh$f<Q25O2QK!#gQ+f!4UT1f!%}_$f=O2SRq!%np%!sQ%QRq!-U?$L:O2!#lX9!s+S!$Z}B!+lcG!s+$!%$R%!#}/$!3$u&flfsfm!,e^&!3$p+W!#lZ%8Bftf3frf2fyp!>NY&_p!=~m%3Cp!7$t%87p+088OI!#ls-!s+$!'kYGi423H!,f^$42i433H40!s3$3i442r7!s2$4i452q!s2%5i463H43!s3$6i473H42!s3$7i483H41!s3$8!sk'93H!,gM$49i4:2r6!s2$:i4;2q!s2%;i4<3H!,gx$4<i4=3H!,h3$4=i4>3H!,hF$4>!tr'?3H!,he$4!,h%$!'mg~!'mg~!'mg~!'mg/pB!3+=~!3+=~!3+=h!#uI$Q1O2SRr!#3Z$!#uI&!#u>$Rr!#n?'!#u>2Q3!#u>04QQ;!$1+,!3gj+5RQ;!#g1&0O2SRsfyQ>oQ>qQ!3be,Q!#M/1;@!#JO2>xQ!3bO'!#Hx-SRt!#H{1!2|X,!$ss+?nO4O4SRu!#H-Y!+[6H!4,++RvO7SRw!#=I_!2v\$!0[a+R!2v\N!#F:V!3bL1!#D:$!-oT&!#F:AyQ!3bL6!$$@`!2BE+!#Vq$zO2SR{!#<?%!2E>$R|!0~J+!3b&$3!y~&}!#YY%}!3b&>!$$u<Q7dQQQ!$@v$R~!#:+$5RQF!#|/%S0f7f8!$$q5!$7gNQ1O!$7g:!$7H>Q4!$7H3:Q!$6j-Q7QQ9!$#\GQVQQ5!$#;0QWO!$#3@QY!sZ&!#~j+QZO!#~b@Q\!sZ&!#~A+Q]O!#~9@Q_!sZ&!#}p+Q`O!#}h@Qb!sZ&!#}G+QcO!#}?@Qe!sZ%!#|v&QhQQfO!#|c1!#|]%SS1!#sN+<u!#E;'QQiO2Q1y!#|d&!#aT,S2Q7N!#||'S3!#s/2!#|8%SS!,Ze%S4!sh&!sf'5Q<g!sL,6!#rp2!#{x%SS!/{n%S!/{n0SS8Q<m!sL,9!#rA+Qp!#a--S:Q<r!#{|'S;!#ri/!#{S%QJT!sV,<QQr!sE'!#{8$SS=Q!#w41@!$2=2S>!sQ&?!#w75A!sT4@Q!#w4-S@!#Ik&1y!s3,!ta,AQ7N!s>'SSB!#w:;B!t64!#yB$SS!#ik%SD!wK2EQ<gQ!sL+F!#w=5!t$%C!t$4G!sZ&H!we&H!we2IQ<mQ!sL+J!#wR/!s}+D!s}4K!wW%!x//LQ<rQ!s?&SSM!x/0!sp+E!sp4N!sp%SN!sp,O!w3$!s?%SSP!sj3F!#t22!sN%!4^7$!#xTN!3a@'!#kI&?LQ!#k?'?NO2Q?M!#sx0!3a3%!#k%/?P!w{%?!+z}&!sU&<gQ!3a?%!#jf2!4_o%SSR!w[&R!#s33!4`:'!#it&=T!$$F2!0572=VQ=U!#nJ,!4_3'1DQ=XQ!#wO1U!#o<%!#wOB!$e$$SSS!#s[,STQ!#n^-S!+}8&!{}$!s3'!vU/!s;&!#wO;!$c~$SS!06d-S!06K%SW!{z&W!v}4!sI&!#wO;X!s}&!4y@-S!06w%SZ!wB&Z!wB4S!4a32!#wO-Y!vV2SS[!w+&!wd0!s<'!#wO7!6;e%S\!sm/!#~o%S]!x1/!s<'!sg2!5zE$SS^!#wO;!#|v%!#wO-!05s&!#wO'!1#a&QR8!#wE3!sB%!#wE/R!6?]%R!4vw$!#w81!#|Z$!#w8/R!#=8%R=!#w'6_!#vU1!tb%!#{N%!#w'3`!sT2RAp+07a!vJ-p!#{H'!sF$C!s+$FQRHQRIQRLQRMQRPQRQQRSQRTQRVQ!#s%$!#rouQRZQR[QR\QR^!#qQM!#K91!#nQ'!,ap'!#n8'!#p/@64O2SS_!#p&/`!#p&,SS`!#p%=!,bH+=!#oe32O3SSa!#o\AS_!#o\/`!-FC%O!#qH@!ud5SaQ!tw2!#N5+O!/skF8Q!4^$;>E!+WT'>A!4_#-!#oj~1QJ!4R`'Sb!sVA!,_J$!#o_d!#nq_73O3!,_'0!#kEqI!#kECR!urG!3luD!#k:~X!3keG!#k:<!,]bF!#jM,!w@;!3lmoQ5O!~J$cQ!3lmR!#T_'!%E&-!#lEx!#l9\oQF4Q1pf7!#IF&!#l#6!%EB%!#kA1:Q!%jJ%Q!#k9$4!#lM%!#]o&>f!&rk$!3m2$!7xP%sQ4nf7O2Q!4U%$>h!3l\&>ifBO2Q1pf;!#k/$!#m4,!%YA2:!#P6$!#k>'!&pG$f<O2SSd!#k>0Sd!3lp':QQ!=;C%!u=%!s+\!#k?S!#k3EkfO!#k/2V!#k/&:flf2fqp!?G7&Mp+01Wp!>qK%3;p!7y@%7op+080!4Tl0!#e>,!+WcE!#jH%!zO$4!zO$4<!s+$!st$!#iY&p!#iR~!#iR~!#iR~!#iR~!#iR~!#iR~!#iR'P}O2SS!#Z~%!#iR0Se!}N+!#_F37!#iR08Q9UQ!3no'`!3no+!%$d4^!#Rx2!%'k%SfQRsf1fW!#ih2!%;{Ur!#;0C!%;{gf!#9jGPfQ!3m$0O!%;{YPp!%;l1Q4nf!vY$!1RR%Sg!3lO8!%;l<R~!%JK$S!'-,1?jQSf!%0C4?kQSfO3SS!%=,%Sh!3l4M!3ke3!s+/:\!5o2/!s2F!#G&[K!3qxAK3!%ak1SSi!#nc_K!6,i$!%cr3!3j`XQ!3iS:!|y+Fp!%1i'!3iI&T!3iII!3i-,!&QWD!3hYD!+e1,!#p%B!3hY-!%I2'!39J$!#IP'!#p;a?yQ!3hN0!$-E&6b!|[&!@p=$3!#?<E!|S1QS0!#oP&!%$9/!3hVB!#oR0P}!#xP%!%$;G!3hV=!#7I$8!$r<0!3hV0`!3hV2j!%0H&IQ?{Q@0Q!3f$4@2Q@4Q!%0;ZQG!3b~DQF!3b~>!$r\$D!uM1IQ9SQ@5Q@7Q;}Q;~p,!3bP2T!u5'AQ!3[D:!w}2SSjQ!3Zt%!sc+LQ!3W=,_!3W=3!%-02!&[g7;}O!3W=&Q@SQ!3RZ0_O2SSk!%xY16_!sz>Q;~!3RZ7Pz!0-:$Sl!$$@6Sl!$$@;!3RZ-P{!3RZ2!%2F'!3RZ$lQ!%1v$QIQSj!#wyN!3RZ=!#wy>!3RZ-!#wy$9Q!#wy/!3RZ,Q@`Q!3Ig&@gQD>O2Q!vz$Q!3I',_!xp0!w%%;!w%0!vs3EO2SSm!/36$!vs2m!&oH%!u-6L!vs1!3I'+@qQ!3EG'!3E,4!%/w2!%8^-b!3E,%Sn!%03@!3E,$QEQQE!3E,'QEQ1!3E,6a!3E,%So!%0G3Q!4SH%QE!%0G'!s1$!w3'wQ!3B]/Sn!3B]$T!3B]7!3BDJ!yK2!3BDGQF!3BD>!wU%OO4eQ!3B?$P{!3B?H!3?&+!si$!3?w'QCO3O4SSpeQSpQ!3B51aQQFO!3B5`Q8!s/'7!s\3!%Bu'!%CJ'!%Dx'P|Q!3AN?Sq!3AN0aQQFQSqO4SSreQSrQ!3AI1d!3AI$SsQ1SQD=O!3AI5d!3AI$StQ1SQF8O1O3SSu!sL5A6O2SSv!3A;$Sw!sG69O2SSx!3A,$Sy!2QB$SzO2SS{!2y_$ZQA2QSuQS{f?!s1$wQSzp+06X!s4$yQ!3A,$W!3A,7!u:%!-jOn!-j0'!3A,&So!%C%HS|!3A,5!v_%9zQS|!3A,5Sv!sD-!3A,3Sx!sD,!3@}6S}eQS}eQAAQS|!w4&DO3SS~eQS~QA2Q!3<O$!3<-$!3;c'EsQE[O2ST!,4a$!#J-&F<O2ST1Q1pQF<QAUO2ST2O2ST3!sM0LNO2ST4Q1pQL!4m@%T5O2ST6!t3$!3:h0SnO2ST7Q1pQSn!sS&8O2ST9!xv%T:O2ST;O2ST!sB$=O2ST>O2ST?!3:hE!33b8QAhQ!38/0!30F9LQT!z-$!38/,!'is66!t39pQAr!'gQ06!t48OQT>Q!31TGW!t79tQ!3-=5W!t:7T0QT=QA2!xP%!t:2!#@u$b!3-='b!|p$!tA9vQ!3+@0b!sY=!tH&3QT<!s/$1QT2QA~Q!3&N&bQ7@Q!3%&,B2Q!3#u&bQAUQ!2~A2T6QT;!s/$4QT5!u:4QM!2{f$QM1p+06V!u68B7Q!2{s,M1!sU;!2{s'T:Q!2{s0!2ti-!2y,1V!%az7B=Q!2v7&!2v,1V!2v,6!{f$!s/$7QT8!tB5!2v,1d!2v,%T!2v,-T!2rO%!t_:AQ!2s00T@!s_BO!2s0BQ!2s''e!#6dS!,,,3!,+f'4!#6d&!++CITA!2s'$T!#i8$QTB!2rZ9TA!2s'$TC!sO&C!sO>jO2ST!$4u%TD!2s'9TA!2s'$T!2tN%TE!2s'9TA!2s'$T!2tN%TFQ!2s'8TA!2s'$T!2tN%TG!%_5&!sO59?O2ST!2Z0%TH!2s'9TA!2s'$T!2tN%TI!sx'!2s'5TJeQTJeQBNQTAQBYO2STKeQTKQB[Q!2p$'f!x\T!,0=3!,/v'!2o^6c!2o^STLeQTLQA2!2iw+e!t{&!+j5e!+in'!2oL&T!2oLITMQBdO4STNQ!2kb-eQTMQBgO4STO!s?6iO4STP!s?5!2l<'Q2!2m8$TQO4STR!sP?6!sP&SO4STT!t;6oO4STU!s?6qO4STV!s?6sO4STW!s?6uO4STX!#=^%!yQ$ZO2ST[O2ST\O2ST]O2ST^O2ST_!#=c$B~Q!2m\&QC1Q!2kH28!#7s7C3Q!2i428!#7m31!#dp,9zQTM!%K0$T`!2i40T`!2i4/QC6QTM!2i/-QC8!/B:+!u]$!2h\&!s1%!/B+3TNeQA2QTOQT_Q!1#6-DF!$cm's!s6&!1a[3r!#ja+d!$?G2T!%?:$ST!1/e&TaO!t,'!s?%!2_R&!$A$$!2AQ&Td!$Bb/!s+%STe!1bqB!/~kJ!2;S&TfQ!#>]&70!0~\/O!tJ3g!2[X%!tw&!2:d%T!$~j$!$Q[$T!61H%Tj!ud'i!0#-1!sf%Dv!s[,!$<F/!t:'k!1#s'7!&wo-Tl!$9_%!t'%l!t'2!1Hs%STm!sv1!/SV<A!&9?'TnQCCQPkQP!>TC/ST!2`R05P!2`R3T!2`R&T!2kV+!s>$q!1fX2!%In&!w$&wO2Q!xm+Qp!u&3!2a%0;!/&D3Tr!,oF%!v'%rO!2a%<=!sc3!,Xg%!t?1K!-{&'Ts!sn&JO!w%/JY!wn3t!1'51!$%n;!&Rk4!2`/'STu!sE&Tu!%#mI!s+/>Bf7!#nF,!s2-STvf3Q>E!s<1!%$/97!&f=$Tw!2`nP!2^KD!#nVV!1<|%N!#nV2!sr]!&=^+!sr'>KO8O8STx!$3BZ|!0K@H!sd97zQ!5p?]D3!4zq^D4!$620!1i\-!$3&k!$2|X!#9m&!2`W$!'u`+!1,p+B?QTcQ1u!}q0D8Q1oQHp!0LI&=rf=!s0%B?f?!#3&'28f!-$Q$O2STy!sh/!s+>!$10N!$1&8!&uD$?!&uD,Q1pQS>!#VG%zQ5RQ!%U&%ST{QQtp!&v}'S>!sa%!#4~1?!#4~7f3f4!&a|$3p+05Op+075OA!#?J+!1/=~!1/=Fi4!2`P&7!$uT$@i4!2`P&8!$v`$Ai4!2`P&8!$v3$Bi4!2`P&8!$2d$Ci4!2`P&8!$vq$!tF%JQ<W!2[?+!-+l&D!%Bm&5UQDIO2QDH!$R}0!2Z~%!-+;/D!%BB%DK!#8x/Q<gQ!2Z~%!/@#3!3&q%T|!z,%T|!$R83!sI&!-'F/I!-''3Q<r!s<+!/<-+xQI!6G'+Iw!s:$!$Y?&!%di&T}!$_<+F!$Vk$!$^z&FW!$<Z&1y!s3,!sw'ST~Q7N!s>'SU0!$^z2FZ!s@&1!v5%U!%Vq0SU2Q<g!sL,3!$^`2KV!s@&!/>w%U!/>w1U5Q<m!sL,6!$c,,_!$]|-U7Q<r!%fL'U8!$]|/Dg!#?D$D!>Q,'SU9Q5R!s?'SU:!sP'l!s7&;!v`&HU!s7&<!$bv/!#BM%SU=!vk0U=!vk-!s3+!tC,>Q7N!s>'SU?!$bg;!'F;,SU!6XV%U!x:&U!#Um%UB!w02CQ<gQ!sL+D!w03T!$fi%U!$k2%U!%MY0SUFQ<m!sL,G!$bP/F^!v`%!w8/HQ<r!s?'SUI!w80F!%G7$QF!/:9+UJ!so$!s?%SU!sP+!$Cr$SU!/?s&!/AG&U!2d1,F!/RD$TQ1{QFdO2QFc!vu/N!zb$!/AW%UO!-\]0!6Ss%Ff!#Gu/SUP!zW$!/Ad%UQ!$]C/JL!vB%JL!vB2RQ<mQ!/Av&US!%ZY5<!x%/!$_E%!vT/UQ<rQ!s?&SUV!%Z_5=!sh/!6@z%UW!sh,X!z$$!6A^%UY!sb0!+K+-U!2d7%U[!vx&!/@?&U\!vx,J\!vx,J]O2QQt!vx/]Q7N!%h+'U^!vx0JaO2SU_Q1pQJa!v{2`Q<g!/?m'Ua!v{1!-?c%Je!v{2b!v{$!/?w%Uc!v{0!6Pu&!vi/dQ<r!%gb'Ue!$eH,;Q=!2]z+UfQ=!~>$=?Q!$_n'!5OL%Ug!$_q/!#8_&7@Q?>O2Q=D!v'/h!$_j%!&v_%Ui!5QF0!#^I%=F!$_m/SUj!$_p%!5O\%Uk!5QF0!$lo%=!$lo1Ul!$_v%!6N;%Um!$_y2J!$_y2SUn!$_|%!sA%SUo!5QC,Kp+07K!sR,pQ=J!s?$MQ!%Wi'M!%SW,Uq!%Wi/N!#Q~$Ur!yF,5RQUr!xg&Q1y!s3,!t3,sQ7N!s>'SUt!%Wi5O!s~&u!sJ&!38?%Uv!yh2wQ<gQ!sL+x!%Wi5P!sp&y!sJ&!%m[%U!6X{1U{Q<mQ!sL+|!%Wi2Q!sm&}!z/5~!}r$!0U$%V0!%Wi2R!s`%V!78a$QV!,N?+V2Q5RQ!s?&SV3!sZ,S!w8-V4Q!$cxlf]!%W,$V!2eF$!/H$%!#9$$SV6!$d9$fm!/H-$V7Q1oQ!%WH&!#@f$SV!#k}%!#Hh8!2d/N!s+/@Z!/C>/!s2:SV9!$@|]Sb!15T$V:!#Q9Y!2c,VEBQJwO3SV;!$_|4!2`[jQ!2^,0d!2^,'!/bx$SV<fk!#xa%7d!$TV'64p+07Z!1@=S!$T8~!$T8~!$T8~!$T8k!#fR8pO2SV=!#e/0V=!1Au3TM!2_e/!2_W-eQTMQ!2_I&!s1%!#fR4O!#fR$PQT^!#fR+DEO2SV>!tD&DD!2_I,V?!#hz%EXQ!2ZH,d!'H596dp!:|r%54p+06Z!1<I1V!#iq&EiQ!2N;0d!'GF?!s~%!0D['!t0$6ZO=SV!#R%,!#jM:mO2SVB!#aW$VC!v|,B!2Mz/VD!#jS'!2Mz,!2Ml-!w#%{!w#,!2M^5TP!w#%RQT]Q!1jc45RQF!#I4$SVE!%9N$V!1U~%VG!xk2G!#jt3TbQ!#idD!2MWETfQTgQTjQTkQCrQ!&3c%!tz&Qc!#dc4!#iU$!3Es%!u5&H!&,e%!#dc7!#L%&V!sn'U@!#dc-F^!#dc1VJ!#h^;TnQToQTpQ!#gb4!%42&VK!u2'm!#ge/!3JZ2VLQTsQ!#ew^!s/%;R!-P[,x!#v,%!'^w:!#;N3Tvf2QF1!#eXI@Z!sO$!s=3!s63>DO4SVM!$v,H!#cfD!#e'\Rm!#e'2!1jS]E?!#d~G!$ok@J!-I}O!#fX<!#er]7z!#er_3!#er8SVN!#ew~!#ewJA[QTcQ=r!|s'O!~e&!#5Q&f7!#5?%P!#3_$;g!sP'Q!sP'oQF4!/J#$KQ1Df9f8O3Q!0W{$P>!5_G'u!$qZ$!s},1mO2SVR!~D1!s+D!#f;d!#f-$TzQ1pQ7dQS>!#v,$V!#II%T{QVS!#f11!#6G%T{!#64+f3f=fWfX!#eu-OB!#:m+!1n/~!1n/J4!sb$4!sb$4!sb$4!sb$!#e4-!#:_%!-jz/5RQFE!#[O$!xj%!%9V&!-jr$VT!#;:%U!#PN$!s6&!#eZ0!s;&!-jo55RQF!#`~%V!&K[%V!&K[%VX!#PT$VX!#:8/Q<gQ!sI&!#e{2!&K8&V!/rQ%VY!#e{3!sI&!-jC25RQFN!u[/!sM&!#f60V!sc3!u:,Q!sc/[!sM%V[!sc+5RQ!s<&SV\!s`1T!s`/!&LD%V^Q1DQT}QT~QU0QU2QU3QU5QU6QU7QU8QU9Q!#cu$!#cj$U<QU>QU?QUCQUDQUFQUGQUHQUIQUJQ!#`5$!#`&$UMQUNQUOQUPQUQQURQUSQUUQUVQUXQ!#\w$!#\Z$U\QU]QU^QU`QUaQUbQUcQUdQUeQ!#Z'1UgQUhQUiQUjQUkQUlQUmQUnQUoQ!#WG1UqQUsQUtQUwQUxQU{QU|QU~QV0QV2Q!#SY$!#SGoQV5Q!#S-&QV7Q!#Rm0Q!#>fL!/qy'!%6n+xO3SV_!sO'6!s=$a!%7~%!#?B$!2G?,!&#>$SV`!$6R'!#?KK!#>X&!#T70>D!%~h-!%~t16!#?t5!sm'6!t16?T!ss2:\!s,$!s`3!2'b$O4O4SVa!#U-YRk!0m_G!s=:!%61J!2G:$!%611E>O3!%zP0SV!5eLZSb!#@^H!#WB`!#W<%>QRl!-gj$!#W?,SVc!tLC!/=K,!#BNV!'VD$!%xf+V!'7:+!2Jw+!#@Bg!#@<&!#@&;oQD7f6!%2k-!-dO&PSf5O2f7!#c8,V!408$?f9!-cc-V!/Kw&5Uf4!'ck$!sX,fQK\Q1pf6!%2H%s!$#4$!#Nu'!#?wo!/0%+V<Q1pf!$:k$fdfkfefOfVflf3fj!%0o&Gp+07Y!0pa0pB!#[?~!#[?~!#[?~!#[?~!#[?EQ1O2SVg!#UR1g!#[?6Q2O!1aD4TQ!2C<-!$Bv$:!sB-SVh!#WW'Vh!#WW5R!#WW$TQT\!#WW+VF!tZ,E!%/T$!#n1$!#;N6!&oG,!%ou^!7d^F!%npE!2N[O!%@j+!#4AV!#4/:oQ84f3O2QR|Q!2:J$6O2SVi!v{&R}!~y:!$|i7!~U+!'Qt%!%2{,e!%2{6SVj!#KM$Vj!#KC$VV!6Pn&X!2Nm9!u40!2Np,!x<\:@QRv!x<~!x<4!%FU$!2O4b!x<:f3QRz!x<%V!ByK&3!{{,!x9Z!|v%j!woG!#3?7P}O2SVk!%9k%!}c'k!tf,!#3?,6!#3?6S!#3?=SO3SVl!#3?+l!#3?5T!#3?$UQT[QA2QFwQ!2N['!#c/5!2;h'!u>&GB!#bE1!2;6%!#b&2!$NM]!2o+&s!#pC%1!$NJ-Du!#c<4!%rN$!#wq$m!#xS%!wm%m!$N14VH!sP&n!#zN/!st&VIQ!#cZUVKQ!#c&a!0ya'GZ!%[f%!$J-$Vo!sP&Vo!$J-VD!$J-;Vp!#cTDTv!#cO+!#K8,!#c,~!#c,B!'q;-!2<U'K!5\4$SVq!2N~tK!1:'1!#`J&!#`H~!#`HHF!+FK/SVr!#3p+28f4Q!2I}'O2Q!#`A-=r!#`A$oQA[!$GK&Hp!$GK&=rf?O2Q!$G9~!$G91!#_|,fS!2Ny$SQ!$Fz3!#ZZ%!+&a+S!/D?3f3fHfV!#_}/!$Fo~!$FoQp!#_}FG3QG7QG8QG<QG=QG?QG@QGCQGDQ!2KE'!2Jw$!#[v~!#[v~!#[v~!#[vo!}43!2Ks?!s+/:\!$/VF!2L?<!$/oH!$/P~!#W4,!#6h1>J!/@62!$/c6!#6`P!2L?CJ!+-]:!2KTlQ!2I|0xO2SVsQV<fkfxp,1S!$0h$f{p+064!$0e~!$0e~!$0e~!$0e~!$0eU9GO2SVt!#TL1t!#TL6!2K\-!2KN-eQTMQ!2K@&!s1%!#Gr4U!#Gr$VQTZQA2!1\3$!$/P%GVQ!2Ed,!2EZ5!$0<$!$072!'_]&GhQ!2:,I!$0+,O=SV!3V{ATM!%Ch$Vw!+0l$V!3V{+Vw!2:,/Vy!vA+!2:,,!29w-!vA%w!vA,!29i5TV!vA%WQTYQ!1_Q$V>QV?!#?T$!1ae4eQ1SQDE!%A7&6RO3SVz!#Wi&QH1Q!2+?Bdp!AW|%!$3>1!$4H&!2+?6VzQH7!1OY+eQDEQ3=Q!$4e'H9QH:Q!$3{0!1J7/DG!1J71DG!1zd/n!1J4-DJ!1J4$V{Q!1yc+J!+Bk$V|O2SV}!v=%!sG2!1J4'V~QHHQV{QV}!sJ3HIO2SW0!1J4$V{QV{!1J4%V{O!1J4&!s=$!1J4NV|QW0!1J4bDJQDJ!%H:%DJO!1xu'JQDJ!1J48QV~!$yN+DO!#y0$W1!#Op&O!$2S-5RQD!$]b&!#G>/W2!1xcj!432&W3!#QR+3!$xv/X!tJ34QCKQ!#Px%SW5!#QM&n!#QM4Qe!$xP;W6QCK!0uE'W7!s^&F]!sl%JA!sT18!$6QV!'?K&W9QJU!vt,T!2|01SW:QCK!$VV'W!+Q=$tQJX!tZ%U!@3%/SW<!3^zA!yZ&pQ!2B\%!+J73!2D&+W=!sE&W=Q!2Bz&!$6l@3QVM!&vOI?T!#RCt!1xbD!$3z:H!3nB$W>!sgCG!3oM[4Q>RO7SW?!sg+!1w:&!#R;{!xrAD7Q!$3H+o!#:0%!4,f$1!$}|&W@!5:Y$p!,:X$W!21?+QG2Q!$3;$;!#R9'!#R/%!&#F&!%:5,sf6!2y|$pf7QL8O2O2SWA!#R=7!#ROmf!3]},SC!$rO$WBQ5R!'G<'WCQJe!#RO%Cp+07A!1x|%NO2SWDp,1Sf3fLfbp!+U/&Qp+077O@!#:6+!#RE~!#REb!1P=BVD!#>R=VCO1Q!1x|:eQ!$I6$!1P,'!1xn-!sC$!1x`&!s1%!#@54W!#@5$X!%E[%!1xU$!1Qp4eQ!1xB/WE!#@$+mQ!1iyF!#@#7!1iy7WEQ!1hU-e!1hU%!#DP'HvQHwQ!#Cv0!#?z%!1bh$nf1Q!1_>-W1Q!#;SgW3QW4QW5QW6QW7Q!#9gUW9QW:QW;Q!#8oO!1_G4!+\$/!1_q,WF!#8z&F!sb-!&?[-!#92?Vpf7QTw!#92?Tv!34,%!#9,r!#7X9!#TZK73Q!#d6'SWGQ!1`hXWG!1`hP!%y3D!#:lf!#:M-!0A,,!#:O~!#:O;Vr!#:F-f1!#eF+SWH!#:F0H!#:F+!4LW$GX!s1%D7!1ww&P>f<!s:+>O2Q!#:-~!#:-1WBfUQ!#9r/Q!#9c,X!#9e-!#9`~!#9`~!#9`3y!#8,:1SQVxO1Q!1bg:!#9`$!1bg,!1bY-!sC$!1bK&!s1%!#9`4X!1bK8Q!1bF'!sl$!1aK%d!s/'!1b;3TQ!s/'SQ!1a_/WIO4SWJeQWJQ!/bN%!1aI?!1S9D!-xie!-xJ'!1`}6j!1`}]!1`sQWKQ!1`T'!1`0'!1_84!1_JFQ1Q!1]x1WL!sS<P}QQ0!sS1MQIMO3SWNO3SWOO3SWPO3SWQO3SWRO3SWSO3SWTQ!1W{F!/:3e!/9l'!1W\6e!1W\NWU!%Py$WV!1W\1WWeQ!s&'!zX%WKQIAQWS!0=x5D!2b~$!0=ud!1N:'!1L\'!'e0&5UQJ0O2QI~!$Q80!1My%!1LK0!#7x$QJ2!$Po3!1My%!%7l3M!$N^$W!8Eo%W!8Eo4!sI&!1Pm;n!%Ko3WY!$Pz6!s<'!1Pm:o!sn5!$QT%W!8F+/!s<'!sh470!%>d7Q1!0<-NS1QS2QS3QS5QS6QS8QS9QS:QS;Q!&rb'!&rW$S?QSAQSBQSEQSFQSIQSJQSLQSMQSOQ!&m^$!&m<%WQ!'jz%SW[!%$M+Q|Q!%$C-!'jr%O2QQ}!$CO,W\Q7N!sC'SW]!%$;/R0!x_%R0!#Z2/SW^Q<gQ!'j_&W_!%#~/R!#h<%R2!%#i0W`Q<m!'jO'Wa!%#/+?E!%#W-WbQ<r!7T2'W!%/8,?HQ?!4sQ'SWdQ5R!7SN&SW!0?1$JQ!&m01!8PZ&!+PS0Wf!&m3/=P!&i2,Wg!vV0W!4m5&Q1y!s3,!tT,hQ7N!s>'SWi!&m+5=Q!t+/j!sP&!1^]%Wk!vy2lQ<gQ!sL+m!&l};Q!uO2SW!#_I&!'wG%W!'wG0SWpQ<mQ!sL+q!&m$8R!s}4!%-F$!wh0s!}#$!%-_%Wt!&m-8S!sp4!%-F$QWu!sp,v!w%$!%-_%Ww!sj3T!x+9xQ!%4A'!&rX$SWy!%4A/V!x1&!&m4'!&rW$O2QSS!x'/z!%4K%!&rv%W{!%4K/S!~=$pQS!t3%!vh,|!%4K%!&rH%W}!%4K/S!#5C%S!#5C0SW~!%4K%!&r$%X0!%4K2!&qE%!w1-X1!%4K%!sA%SX!&mL,S\p+07!#4k'SX3!sm&!&qH%X!#3x$^Q!$#?~!$#?Lfu!%0E$X5Q1oQ!'`A'!%0E$X6f}!sE&7Q1oQVsQ1pfx!sE+!$\uB!s%/!1O,?!#cv&:Q!1ND/!s=-qO4!#dT=Jr!0Cb,!s\,!s6%Jtf5QJo!#FM'!#RgA!s=:!'V1J!1L|=3uO2!1L|3X9!#ecZ!1L|G3{O2SX:Q!1L|/X;!$[9~!u}%!&J1,JzQX:!uj0<!#Vjv!1LU/^O2SX=!#V\GX=Q!1LR1X>!v<~Q1DQ!1L--K1QX=O3SX?!$--bRh!1K;~!1K;9!'ae/SX!3W4+!1G0zp!'X|9Q!1@t&{!#F\$XA!#9#$fmO2SXBf=fmftf{f!;ED$+085fnfuf|fBf4fsf3fzf2p!C65%38p+07k!1@wTpB!$/v13i4E3H4!'S,$Ei4F2r!'Qe$Fi4G2q!s2%Gi4H3H!'RX%Hi4I3H4!'Q~$Ii4J3H4!'Q~$J!sk'K3H4!'Q~$K!s+$!s2%!t2%!sQ%!sd%!'SQ%!s+$!%\z$!$1U~!$1U~!$1U~!$1UZ!0;{?WU!1BW;XCeQ!s&'!#P{+BQW!1BW5GQ!0Ac6QKIQ!1>N2e!{=&4Yp+06[!0=wNWU!1>N6XDeQ!s&&SXE!tx-CQWQQ!1:i=WV!1:i1XFeQ!s&&SXG!uj1PQ!t&3OQ!sJ/WLQW!1:i+QKSQ!1:L$VU!#T32!1:L2!$}D&!#Sd'V!%ad&!$~1%!$|l$O2QVX!$}~1W!#Sl4!$|{$pQVY!#Sl3!$|{'!#Sl0!$|U%SX!%Rt%XH!#Sl3!$|x3V\!$}B2[!sH3^QV!'6}/!$|[%Q!#Hr$Q!s4,<W!%cr&!%d_,!+8Q&!%d_%!%cR$O2QU1!uy1!s@&!%`d/!%c^$pQU!'HM0Q<g!%c[&!%`62!%cJ&XI!uy&I!#Vg4!sI%!%_X+U:!uy2!%cx&!sH,;QDl!uy/!%cp%!uy&!&$:&!uy%!%c$%!uy,UA!uy0!%bC%O2QUB!uy1!s@&!uy1!&8[%UE!uy4!%bL%!uy3!%b3&X!7~g%X!7~g4!%bo&!uW,K!uy2!%ba&!sH,LQF!+:f/!%bY%!uy&JD!uy/!%b+%!%ba,e!#SR+JJO2QFf!xl2!%b%$!%^a0!6,_%JL!#Ry/Q<g!%a{&!#Rs2!%aP&XK!uq&K!uq4!%b4&!#Qa'UY!uq2U!8{h2U[QU!#[a/!%aR%!uq&!%ar$?!$hV2!%al%!4N^2J`!v$-cO2QJa!v$1!%a-%!v$1!4Qg%Je!v$5d!v$5Qy!uu%Qy!uu4!%a@&!%`|+!{c3!926&!sH,?Q=>!uu/!91N'DQ=CQ!#T0'!%`g$!#T,/H!#T,+?BO2Q=!8/o0p!%`f'!%aB0!&?k%=H!#Su/!#Sr%!%``$!+:C5!%`E%X!%hL%XL!us3!sK,!%`g,J!uu1p!9/]+!sJ,Mp+07!8-m-p!9/:,DQ=OQ!$Sy~!$SyRQ!#Rh4!#~i2!+1V'~!%0k39O3!%0h2>xO3Q!%0O3!sy2!0uD3!sy+;R!sy+!%1l'!1DM+uQ!+1p0!+1l<!%/_^!#J}?!+'i$!'?<M!%-z^!0psF!%,vD!+i+D!%-@D!%,k,!1A--!#MObQ!#Z&5!,X3+!#;@%!%,?&!%+h$!#AK&fQ!'8b$5O!%FD&7f6O3!$9R$!'8W&!1A'$V!'U{%28QV!:|I-!1@pI!#~sOf0!%,8:Bp!CQ7%7Z!,g<0!#I+,!$Wo~!$Wo~!$Wo~!$Wo~!$Wo$!#KDB!'lT7O2SXMeQ!s&'!#J0+M!1Bp2K_QVT!#w5-!1B`3!{d,!'ub,!%#3D!'tLD!'sw~KQ1!1B;&!'siI!#Z3$Ry!1B;'!1Az3!'&__R{Q!'sS-2<QR!4X8+R}!~W/!4ThQf!'sV&TdQ5P!&]R&QYf=f>p+04Y!'sH3!ygA!'&i7O2SXNeQ!s&'!#Q'+FQILQ!1=g=WV!1=g1XOeQ!s&'!sm,!1=g6!1=\cKiQKkQKlQKoQKpQKsQKtQKvQKwQKyQ!18`$!18=R!#{5vW[QW\QW]QW^QW_QW`QWaQWbQWcQWdQ!#xV-WfQWhQWiQWlQWmQWpQWqQWsQWtQWvQ!#st$!#sR$WyQWzQW{QW|QW}QW~QX0QX1QX2QX3Q!#pW~!#pWUQX5QX6QX7Q!#o}O1DQ!16M?!#o3&;Q!15g;>D!14l:f;QL3!#pG=;QL4!15'9>B!s{>!sI%L5f4QL1!#pfJ!#oO\YQ!#noF!#mkD!#lE~!#6~,!#o[%!14{&J|!$s`2!#lXh!+G'EX@!t-Z!2=mH!14FjJ|Q7V!'bW+!sr+!13w~!13w-!s+$!13n/QL;f0QXAQ!#mN+!'BG4fX!'BF'p+01J!#mp$!#mk<!'Uu$Ip+038!1-F^!#mp&!s+$E!s+$F!s+$!sz$4H!s+$!$Ds$J!sJ-!#mA~!#mA~!#mA~!#mA~!#mAN!1/~:XPeQ!s&'!#?O+!1/~NQL>Q!1+4:Y!#m;Q!1+45XQeQ!s&&SXR!tr1IQXR!1+4%WK!'6h<!0]B+WU!$Er&@QWTO3SXSO3SXTeQXTQ6?QLEQXS!#QD$LE!0[Z2!1'[4!1'O%XU!0c+8!$E$L!s?&!3+0+!3'i'!1$V6f!1$VCWIO5O7Q!uT%VdQXVQ!1$Q3!u+%!t~%WIp!0?4+!u$H!0QL<!1$26g!1$2AXW!1$25hQ2aQLSQ!1#}9!1#p4!1#h'!1#`'!1#X'!1#P'!1#H'!1#@'!1#84!1#0'!1#$'!0~[+cQP}!,@G$!0{JC!0z^$!0pNFQ2!s/'6Q!0oo2LjQ!0oS'!0oB4!,X[$!0o'3!,Yv$4Q!0ny3LnQ!0n]'!0nG'!0n64WM!0n67WL!0mD,!0lu1XXQSq!~:'?Q!0l`3!sF$O4SXY!|n&uQ!0l[1!|U;XW!{8&SXZQ!0l[+XY!0l[$Q!0hq5XS!0hq5!0Vhe!0VI'!0hR6h!0hRNX!;3G'!0hM6!v%%XZ!0hM6QM3QX[QM4QXXO1SX\!0hC7QM6QM7QX\O2O!0h/%X]Q1KQ!0[5%!0WH@X[QXX!06R2!0W-+!0[5&X[QM;!tU&^O2!0/r$X[!sj%M>!s@&_O!0gJNl!wlTg!wl'O!w[17!tV$!-qq&6g!09k0!0gG6i!0gGNX`Q!wB0!v}/!'ED$n!0F~@6jQX`!w-5!-x>+6l!#5`%j!-x>0!wE+`Q!w=-!sP&!w5:!0B[8!0[#^!0Z%5=!0Z%9=O3SX!0L76!0Xi;!y'2!0V+n!0dd&X!0J@IXb!xV=!0X9AXb!|U6L!x65b!x6/b!sb&!x63!v/0!0V%e!0Ub'!0dE6l!0dENXcQX\!0dE,!v@+2xQ!0XGAXc!v@6!0V'+!0cw&Xc!v@/c!sb&!v@1!{H:!0UW]!0TY5A!0TY9AO3SXd!{H7!0SA:!x9'71!x9T!0EW%QC`!x$17!|9$!#5G'l!#5G0!0a06n!0a0NX\!0a0,!{l,UQ!0V22Q!0U;~Q!0a#,Xd!z_Je!y|6!0U;+!0a#&Xe!y|/!0U;%!y|3!uu3!0`v&5!0X;A!0Uim!0UJ'!0`T570!0`TNXf!v76!0U0+!0`:&Xf!v7/f!uE%!v70!}3:!0T\]!0S^5E!0S^9EO3SXg!}37!0RI:!x00!0]E&7!x0B4!x0&!0PRn!0]E&Xg!wwJh!ww6!0RK+!0]E&Xh!ww/h!u4%!ww1!uP/5!uP&!0Mfn!0\~64!0\~NXi!ua6!0Op+!0\d&Xi!ua/i!uE%!ua-Q!0\dCM~!/FRZ9!/Aq-7!/;=/7O1QN2!zo&N!/AR@7!0[z97!0[z%Xj!{B6!/AU=!CnT[7!CnTP!yV+7!yV&9!yVT!'Su&<X!s/&N!'NQ%!0[[76!0[[N!yS5!0OM+!0[[0:!u,T!'PF&<!-1~&N!#<T&!0[[&Xj!{LJk!z}/kp+078!z}1!/CQ8!>1Y%7!>1Y$SXl!uR+=!0VH/!|5$D:!/@-@8!/@-'6!0Nk&XmO!0Mm2!0Z|@8!0Z|%XnO!0NN8SXo!0Z|7!u10!w]/;!w]T!'S$&<!'SK&X!#?&%!0Z|'X!'ZuIXp!0Z|,Xp!vh%!0Z|E<!w]&:!#Np0!0Z|0:!#cz%!$xp'7!0Z|P9!wu+7!0Z|:!0Z\@9!0Z\KXoQM|Q!0YLH!Cy`%7<!ur1!0YI/!0DG5!uq5NOO3Q!0X<@;!0X<f!?^R%7;!u#1!0X<0;!u$38!u$7LO3Q!0WS@:!0WSYOO!'W,0!0WS&QN7Q!0U42P!sR2!0Ty$:!#:uR!}4$>!v@$!0J3f@!sz,QNcQN<QN}QO0Q28QN~!'/i,Xqf!/8o'BQ!0Ps->O2!uN0!$H6$Nc!si$!0P]'}!vp%!0P]5!uB$4!sk3!$J^&N!,#L%N}Q!0PX8Xq!%P@$X!+v%$K!s=&OX!0Eh8XrO2!sF$0!0Eh+!u^-!-Rb-Xq!$M1%!sT$1{O!0EhX@QO1!/M3%>!/M32>!0M=%}Q7aQXqO1!0ORjAQOTQOpQNRQ!0Me<?!0Me%Xs!{_/SXtQ28QXs!s9/uf0Q!0K;A53!+D41!0Ju/X!83c%Xv!wm02!/\_4!0JuEXv!w]%Xt!x3+!t}/!x30u!x3+Xt!x3]AQMsQOTQ!0Jm'XtO2!0Jm$!/R--Oq!0Je$Xu!x9'p!#6V$!0JeDA!0%Jlp!/\<$!'L:/!/BN2X!#>n3O!36M/SXxO2SXyf!/DE8A!0F2$Xz!/DH5A!%Y|2!/DHN@!tx5{!0F2<!/DE4AO2SX|!&|$=!tm$!0@R+!tw$77!/1~7Xw!%n9$X!/GM$!/1{&XyO2SX~!/1{%!vF$Y0!/vn7!u1,!/vn%!/vk+!t&$!/vk0!s9%!uN&tQNuf0QXz!$kk,7A!u:&!u''!+>e7XwO2SY1eQY1!#6l&NwQNxf0Q!v7$!wr9!st6QX}!/p:$Y2eQY2!/p:-!v8%3eQX~Q!ur$!t6&!/p7=!t8%!02\YBQ!uO%1QXy!02\uC!t,${!#C_@B!#C_'@!#C_9SY3Q!028@B!0285Y4O2SY5f!/;h8!/y656p+05R!|d;!0,C&!/:x:!0#a5!0#\$!t%$!{n2!0#K+Y5O2SY6!{[&!u&%7!{[/!0#0LQOCQ!/{e=6!zG2!/{Y/QOGQ!/x?=!sb4!/x4,OJeQY6Q!u+$!zmEB!su6!/w~HY3QOKQY5!zf$!/wqN!=2[%7!=2[_7G!#XE-E!#XE/EO1QOa!/l$&b!#W^2!#XE/E!/wO9E!/wOV!=3b[7J!/wOp!>U8%7!>U8%!/w;YF!w%/D!w%0D!#3''B!/mc$Y8!/w;5DO1QY8O!#\g@D!/w;9D!/w;V!>V^S!/w2'I!/w2LD!#NL2A!/w2PC!v[+A!v[&9O3SY!2Ju23Q!/w#@C!/w#%Y;!#7G4<Q!/w#<!DBG%7D!#Q$0HQ2cQY<!#Or'!yETEQY<!yF,C!yF0CO1QY9!xT&Y!2Mq,O1SY!$;j$Y>!y,0C!/v|,Y;!sW1?!sW%@O<SYA!tx$!/v|AY<O8SY!yJ:!DC`'SYC!/v|8J!x_3G!#CD3YD!xbAI!xb+G!0hz6YEO2SYFO3SYGQ!/vS@I!/vS5YHO2SYI!/vSQYJ!{q1!/vJ&!DF/5SYKO2SYLO2SYM!/vJ&YAQYMQ!/vEQ!y<$!/vE'C!#P82C!#P8$Y9Q!y,$3SYN!/vE/!s5$O2fUQ!xt$3SYOQY@!/vB'Y@O!/vB,!yi-QY>!yg$!yR%QY@!/vB+!sh$!/vB'YBQYL!/vB$YJQYK!yG,!y4+!/v=$YG!/v=+YI!/v=+J!s=&YDQYF!/v=&QOtQ!/rz6=!/rz1Y!&><&OyQ!/j&M!/fz'5=!#@h2~eSYQ!#LJ7I!/ii:I!so$p!>P'%7?!#LGOH!|%5R!/WD+YS!#LJEI!/ii@I!uh2!tr%!#LG6Y!3SC%YT!#LG/YFO2SYU!#Cj&!}1$V!/WD:Y!$qk%YS!/i[4QP:Q!/\H6I!/\H3H!tx-!&It/!t7&O}QY!4'{%YT!/\H&YUQYVO6O=QYPQ!x3+!#G^0!/\>5!x$%!w{;!/[XB!/[N5!yt=!/[8+YIO2SYW!vr'HO2SYX!vr/!/Zm&QPNQ!/MMG!vQ%!vL2PQeQYWQYXO6O=!wQ$`!s+$!7wu$b!s+$c!s+$d!s+$eQ!/L20pB213g!s+$h!s2-i!s+$j!s2-!/H`$l!s+$!/KU%!s2$!/KM%!s+$!/KEC!sL$p!sLH!/K8c!tl$r!s+$!/JC$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB!/J$$L3Hs!vG$4Li4M5Hfa!:[`$4Mi4N!s5$'!s5$Ni4O2Hq!s2$Oi4P4Hf!/J^%Pf0O1n200212B!u&%2!u3$!s'$i4Q2b!'}D$!$U[$BQ!1YWM6W!$?B%!FOr,SYY!#@JT6V!1d\-T!#@I-6T!$4:'R!#C4%Z!#Fi4!sL$YZ!#Fi@6TO1g055XQ7\O1SY[!$7-5!sn$[!#FuQ6X!1~I[!FQa9SY\!#KB4O2SY]eQY]e!wk9!w@\!=C#$T!w&$p+06!FTC$!tQ9ei4R4P14!z6%Ri4S4Hdd!yY%Si4T3H!/R@$4Ti4U3CF!}y$4U!se$}i4V3Cf!~y$4V!,2Td012Ii4W3Cfc!sy$W!,3%D!tT%X3H!|,&X!tTQ1!t#:i4Y3DC!/To$Yi4Z3_H6!t-$Zi4[3_H5!s3$[i4\4HROD!s4$\!tIC!sF+!,7/9i4]3_H4!ss$]!sSC!s+$y!udG!,8P,!sL?!,8Pm!:cNE4^3TD1!ua$^i4_3TL!s3%_!un?!s`%`3AM7!sS$`i4a3AM!w`%a!v}Eb3AM!x$%b!sSEc3AM!wR%c!sSEd3AM3!sS$d!{GEe3AM!}6$4e!sSEf3AM!v9%f!sSEg3AM!s3$4g!wHEh3A0!+7,$hi4i3Wao!s3$ii4j4Wlbs!s4$ji4k3Ww!s3%ki4l3US!$k{$li4m3L7!u?%mi4n4L14!vO%n!tK'!/aQ;4o3L48!sS$!/bSD4p4L16!sT%!/bTD4q4L17!y&%!#>DCi4r4L18!u,%r!sTEs4L15!ui%s!sTEt4L16!wV%t!sTEu4L12!sT%u!sTEv4L12!v2%v!sTEw4L13!v2%w!sTEx4L19!u\%x!z3Ey3L4!u,%y!t%Ez3L6!w4%z!sSE{4L11!tV%{!sTE|4L2!s4%4|!sTE}2L!sR%!:r'D4~4L10!u+%~!t$D503L8!w_$50!sSE13L5!w^$51!sSE22L!t#%2!sRE33L8!s3$53!sSE44L22!uW$54!sTE54L20!tW%5!sTE64L21!uY%6!sTE74L23!xa$57!sTE84L2!z:%58!sTE94L2!w3&9!sTE:3L9!sS%:!y8?2!sS$;2G!u'%;i5<2G1!s2$<!s^+!#:j8!$$'${i5=3SST!sY$=!zKD5>3SPB!sS$>!sSC!s+$!#=n~!#=n/!tm%?3SSS!tm$?!sSE@3RTC!sS$@!w&C!#L6N2!>u#%2!>u#_2!>u#'!Db[$\p+02!>u#B2!>u#[2!>u#Me!yP'A2A!zb%A!z&?!w3%B2A5!sR$B!sRC!yN20!yN~!yN+C2A!|D%C!sRED2A!~S%D!yLp!0o:%2!0o:W!E:t'C!yL+Ap+02?p+02@!yL'!E:t:!0mi[2F!yLNi5E3HHIpB215Ei5F3Hfl!s3$Fi5G3HKF!s3$Gi5H3HIN!w$$Hi5I4HOU!#4M$!#L1D5J5Hstrm!sU$J!x9EK3H!#4|%K!sSEL3HHD!sS$L!sSEM3HPV!sS$M!sSEN2HW!sR$N!sREO2H!#57$O!sREP3Hsp!sS$P!ziCi5Q2H!#5c$Qi5R4HGR!vd%Ri5S2MF!s2$S!|}G4Z!sLH[!sLH]!sLC!y%C!s+$y!sLH!;6pD5T2Zs!v$$T!sxH!#R3~!#R33!u`%i5U2MP!tr$U!y7EV2M!yc%!#Y5G!#Ty~!#TyV!u:%W3Hsc!u;$!#ZO'1!{K<X4El!=%7$5Xi5Y3Eh!s3%Y!xjEZ3Ew!sS%Z!sS=i5[3HS3!sM$[i5\3HRZ!s3$\!t/E]2H!#4:$!{[+1!#W+:5^3H!#^7$5^i5_4Hfl!sm$5_i5`4HD!#FB%`i5a3Hl!v<%ai5b2!#4o%bi5c3P!#D1$5ci5d2P!sX%di5e3P1!#H[$ei5f3P!4RN$5fi5g4HTA!tq%gi5h4HSPL!s4$hi5i3HA!#3'$ii5j3HD!x-$5ji5k2!tO&ki5l1!tN%li5m1Y!s1$!5~C&5n2m!#<q$ni5o4reg!w3%oo").
Qed.

(** * f + 0x900 -> f + 0x95c (the insert loop's head): bflush's operands sym_next / sym_end (a3 / a4), lookahead -=
    prev_length - 1, prev_length -= 2, max_insert = strstart + lookahead - 3 (a7), the counter prev_length - 3 (t0),
    strstart + 1 (a5); a1 / a5 enter as strstart / lookahead *)
Definition mC_st (Z0 : deflate_state) : deflate_state :=
  set_prev_length (set_lookahead Z0 (ds_lookahead Z0 + 1 - ds_prev_length Z0)) (ds_prev_length Z0 - 2).

(* ILREGSL: the kit's (DSlA6a_1) *)

Definition CPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3); (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3); (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3);
   (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (12, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880));
   (11, EVar 35%nat); (15, EVar 36%nat)].

Lemma mC_blkL : forall regs m1 m Z0,
  DI m1 m Z0 -> AF m -> SPLL m -> ILREGSL regs ->
  getr regs 11 = zw (ds_strstart Z0) -> getr regs 15 = zw (ds_lookahead Z0) ->
  0 <= ds_strstart Z0 < 2 ^ 31 - 1 -> 0 <= ds_lookahead Z0 < 2 ^ 31 -> 3 <= ds_prev_length Z0 <= 258 ->
  ds_prev_length Z0 <= ds_lookahead Z0 + 1 -> 3 <= ds_strstart Z0 + ds_lookahead Z0 < 2 ^ 31 ->
  0 <= ds_sym_next Z0 < 2 ^ 31 -> 0 <= ds_sym_end Z0 < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x8fc)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x958)) : word) M s6a_rom)
    /\ DI m1 M (mC_st Z0) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ ILREGSL R
    /\ getr R 13 = zw (ds_sym_next Z0) /\ getr R 14 = zw (ds_sym_end Z0)
    /\ getr R 17 = zw (ds_strstart Z0 + ds_lookahead Z0 - 3) /\ getr R 5 = zw (ds_prev_length Z0 - 3)
    /\ getr R 15 = zw (ds_strstart Z0 + 1) /\ getr R 16 = zw ((S + 184) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [5; 10; 11; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Z0 HDI HAF HSPL HRG P11 P15 Hst Hlk Hpl Hpl1 Hsl Hsn Hse.
  open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q2 & Q19 & Q22 & Q25 & Q27 & Q20 & Q21 & Q24
                     & Q12).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6a_prev_length _ _ _ _ Hsc) as C184.
  pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6a_sym_end _ _ _ _ Hsc) as C5904.
  unfold cell in C172, C180, C184, C5900, C5904.
  run_gen CPINSL 30%nat [false; false]
    [RVal (EAdd (EVar 32%nat) (ELit 5904)); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 35%nat)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 259)]
    [ds_strstart Z0; ds_lookahead Z0; ds_sym_next Z0; ds_sym_end Z0; ds_prev_length Z0].
  all: try solve [spill_rd | region_sep | bcond_close].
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
    split; [unfold DSlA6a_1.ILREGSL; repeat split; reg1 HR Hfr|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
