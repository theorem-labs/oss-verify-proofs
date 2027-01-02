(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 7fe4e9aba7b73a57a95fbde650af6ebb *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   finish path's FLUSH_BLOCK set-ups: Z_FINISH (f + 0x1590 -> _tr_flush_block(s, buf, len, 1), ret f + 0x15d8 when
   block_start >= 0 else f + 0x1664) and otherwise (f + 0x15e4: sym_next == 0 ? block_done to the epilogue :
   _tr_flush_block(s, buf, len, 0), ret f + 0x1644 / f + 0x1804), the returns to the common points (f + 0x166c /
   f + 0x180c) and from there block_start := strstart to the inline flush_pending's _tr_flush_bits call (ret f + 0x16b4 /
   f + 0x1854). Kit: DSlA6a_1's (               ). *)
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
Ltac2 kr_t_DSlA6a_20 () := KReplay.lz_vm "#%=CC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLLC9!sxT2E16MemRel4cell!tbg6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3add!sC=sub!}b>Z!|p/!|$23nat!sEC1!tG=div!sC=pow!w~p7FNREGSL!~E25Logic2eq00C8!~=UPropExec4getrK!#3kC1K!tL74True01C!se@4BvWf!z6Y:SymEx2Expr2zwC!#4tq;ds_strstart!v{83and00!xX<2le!z=@!yW=2lt!yV=opp!u`s>ds_block_!uc$!vgxym_next!xWY7BitsLib2BR!#9BqF!#3F=mul!w0wlit_bufsize!uCrRZ!t~s9ds_windo!|lt7ds_prev!s~whead!s~wstrmI!~1?0!wFx_!yA$!t$r<ds_hash!t'$!#929x00I!}fU4LibA5ExecF7mstepsF!#9zamkst!#?>m7s6a_romC>!}4g!#<u$203FXG4Walk7nf0_pcLC!#9&7no!#5ZV3D6S@DeflSlow6_6_free7fb_bufp!svk6fb_len!v5z8nffb_raL!#KV;4bool00!#8qX9!#>J$Tac6reg_in!#CD;4lis!#Cd>!sF%1K!tuA2!#:h`6BR_ou!#;UY8DSLayout;dsl_scalars!sqb:dsl_arrays!#3qe9TreeM!s0$tree_len!toc9dsl_pendA!#Kk_9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufK!#UGB2!uq`5cell!x<c8p!#?>l6ZIface7arr_len!sxrge!}\c6p!#@x$!sldhea!z0[Z!#38&z!#38k6p_strm!t_b9zsl_inpu!#=xg<DeflBlkApi6a:zsl_outA!#Xxh!#H7+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_ou!#SF<6of_natC!#5z;length!#H=r:cs_out_!#L`u<cs_avail!#?7]!v\'5zp_in!tps8cs!~Am!yM,5dsh_K!szq9dsh_flush!#f/q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}C&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#Ac^!{J'8z!#BS&!#e]fRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#UA75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#n~A7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!{Mk7A_SHGOT!svpVAR!#6FkSHB!vbg7TrApi6a6ubt_S8!#AOqUBT_!#o?<6modulo!#<yY!#am,1!#am$wf_wsz!suolbs!suk5wf_a!#Kvq8apart_ijI!#{<<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#952Peano2lt!siB5mkrel!#d};3nat!#z=44Znat5Nat2Z6inj_lt!#}Q72eq01I!tN5:ZM!tY,!sw$!vl$!$3+=!#d}$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#j@A1!sxA=!sx0C!xo<4fin!#^4Y:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod!#nUW!#4?'!#Z,%_free:zr_!#My%K!tAA1!#4df4DS6a=ds6a!$&b+!s}k@!s}$!$+h-!t$k;!t$$!#gH%!#8Xc!w?%8bs!#\P$!#49?2!#3sE8!sJF5!~:E6!sIE7!~]I3!spE!#lbY!$5y,6szwrap!#j}l6wrap32!xNlle!#ay$!tpr64!tpk=!ug%_range'!#PC76eq_in!#CB<4land!s`88!s`%_r!sb=one!$AB<9land_!sI$!y@X!#r|%<cell_read_at!$'|^3rdn!#txC1!$N7:?!s<26BvBase=bytes_le_to_Z!v&<8eqb_spec!#8c;7reflect!$=V=3eqb!sC=ltb!u2SZ_to_le_!u:$K!#:i96Forall02I!x4Y!~N%8sidecond!$&mZ!sn+c_de!$-rX!$'[/3mkE!#kz;3app!t/c6NoVa!#zuZ!sm,2F!$->c3F0'K!x'i5K!#8Cb4expr0:!snj3!snj2!snj1!w-j1K!$[F?5Instr;branch_!sX$2!sXT!#D<g9!#Wm$Sym6sh0_rd!#@XE3!#Af?3!shF!#@wE!#@PE4!$?L8or!#4RZ!$Oe-!$1AZ!}m,=symex!#;@$le!#C>H!$O%<9mod_small!#87B1!#7G_9scs!#7Hh=!t^%_of_rev!#VS73a!{-$!t7b7pins_okI!~bi!ySfvv!uJc8vb_go!#9ve8f!soj7rg!so$!#?,_6!#RG$!#kMW!sl51!#]b=9is_nonneg!#VH59SatDivModCZ_div!sP&!sW'!}:;>pow_pos!sNC:pow!tKJmod!tKJ7div_mo!#J$<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#GB;:comparison!#GE=7!sL%!#6$6!#bC:3!#6TC5Psatz!#9g7!sO82!sOK4!#:>=3Pol!$qJ>1Z!u08!u\;!tbL5!sOK7!tLN1!#=fE7!#=CD5!#=C75False!#Jra7flat_ok!#J,<s!#agZ!#3w&sok!t/@fs!#;uc8!#6^%!#7OV!$Xp,6acc_in!ska<rng_acc_litZ!$Tmy4FRsd!t&z3FR!#;6Y7!wV%F7accs_ok!sla8run_acc!$%Fh!$qW&5dslCA!z-c;entry!$|@$!u\a<symexF!#lr%!|v_9sym!$}z%1!#?N`s!uT$!$bMW!t]8!#4P`3run!$ff=N00!$,%@;bv_unsigned!sPA5bv_eq!#6M`reg!{a]!wG+_reg!#EKdchang!#NJd7sr_pi!$[yZ!uJ&5sr_i!#9?ainv!vyc4s_pc!sh`9mem!#OJ^!v-+_log!#~l9x01!#hd;tra!wQb6s!$Y>$!t079False_!#xs[!yL,:!$fw$_sub!sqV!#l`12_free;sx32_u64_nz!#h<<lt!#h<A8BoolSpec00!#[~S!#_Zj<!snj4!#>C|f!tqj;C3!#6s$7tactics<f_equal_help".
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


(* FNREGSL, a2 = strstart (var 35), s0 = strstart's shadow byte as pins *)
Definition FFPINS : list (Z * expr) :=
  [(7, EAdd (EVar 32%nat) (ELit 168)); (15, EVar 32%nat); (16, EAdd (EVar 32%nat) (ELit 96));
   (17, EAdd (EVar 32%nat) (ELit 5900)); (5, EAdd (EVar 32%nat) (ELit 5888));
   (6, EShr (EAdd (EVar 32%nat) (ELit 172)) 3); (19, EAdd (EVar 32%nat) (ELit 152));
   (9, EAdd (EVar 32%nat) (ELit 172)); (2, EVar 33%nat); (23, ELit 2147450880);
   (12, EVar 35%nat); (8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880))].

Definition finfb_raL (X : deflate_state) : word :=
  if ds_block_start X <? 0 then ((waddr! (AddrA.f_deflate_slow + 0x163c)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x15b0)) : word).
Definition nffb_raL (X : deflate_state) : word :=
  if ds_block_start X <? 0 then ((waddr! (AddrA.f_deflate_slow + 0x1814)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x161c)) : word).

Local Ltac fb_facts X Hsc :=
  let C152 := fresh "C152" in let C96 := fresh "C96" in
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152; pose proof (ds6a_window _ _ _ _ Hsc) as C96;
  let Hsx := fresh "Hsx" in let Hw32 := fresh "Hw32" in let Hbsu := fresh "Hbsu" in
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu);
  let Hlen := fresh "Hlen" in pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen;
  let Hw32r := fresh "Hw32r" in pose proof (DeflSlow6_6_free.wrap32_range' (ds_block_start X)) as Hw32r;
  let HwL := fresh "HwL" in
  assert (HwL : Z.land (ds_block_start X mod 2 ^ 64) 4294967295 = wrap32 (ds_block_start X))
    by (rewrite <- Hw32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity);
  let RD152 := fresh "RD152" in
  pose proof (cell_read_at s6a_segs _ (S + 152) 8 _ (ds_block_start X mod 2 ^ 64) C152 eq_refl) as RD152;
  unfold cell in C96.

Local Ltac fbx_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    repeat (split; [first [ reg1 HR Hfr
                          | let Hc := fresh "Hc" in intros Hc; exfalso; lia
                          | intros _; reg1 HR Hfr
                          | intros _; repeat split; reg1 HR Hfr ] |]);
    fr_weak Hfr
  end.

(** * f + 0x1590 (Z_FINISH): FLUSH_BLOCK(s, 1)'s arguments, to _tr_flush_block (ret finfb_raL) *)
Lemma finfb_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> FNREGSL regs ->
  getr regs 12 = zw (ds_strstart X) -> getr regs 8 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x1568)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 1 /\ getr R 1 = finfb_raL X
    /\ getr R 18 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL H248 HRG P12 P8 Hstr Hbs. open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as (Q7 & Q15 & Q16 & Q17 & Q5 & Q6 & Q19 & Q9 & Q2 & Q23).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  fb_facts X Hsc.
  unfold finfb_raL, DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos]; cbv iota.
  - run_gen FFPINS 30%nat [false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)] [ds_strstart X; ds_block_start X mod 2 ^ 64].
    all: side_only ltac:(try (rewrite Hsx in *; lia)).
    all: try solve [spill_rd | region_sep].
    fbx_fin.
  - run_gen FFPINS 40%nat [false; false; false]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (EShr (EAdd (EVar 32%nat) (ELit 96)) 3); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (ELit 4294967295)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)] [ds_strstart X; ds_block_start X mod 2 ^ 64; W].
    all: side_only ltac:(try (rewrite Hsx in *; lia)).
    all: try solve [spill_rd | region_sep].
    fbx_fin.
Qed.

Definition nf0_pcL (X : deflate_state) : word :=
  if ds_sym_next X =? 0 then ((waddr! (AddrA.f_deflate_slow + 0x1994)) : word)
  else ((waddr! AddrA.f__tr_flush_block) : word).

(** * f + 0x15e4 (not Z_FINISH): sym_next == 0 ? block_done (a0 = 1) to the epilogue : FLUSH_BLOCK(s, 0)'s arguments,
    to _tr_flush_block (ret nffb_raL) *)
Lemma nf0_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> FNREGSL regs ->
  getr regs 12 = zw (ds_strstart X) -> getr regs 8 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> 0 <= ds_sym_next X < 2 ^ 31 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x15bc)) : word) m s6a_rom)
           (mkst R (nf0_pcL X) m s6a_rom)
    /\ (ds_sym_next X = 0 -> getr R 10 = zw 1)
    /\ (ds_sym_next X <> 0 ->
          getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
          /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0 /\ getr R 1 = nffb_raL X
          /\ getr R 18 = zw ((S + 152) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_20 ()) [] "#=DPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg008:S1Ef2f1f0O<g009RS1F!s]:Q1DQ1Ef2O8g00:fS1G!sO%5flush!sI$f3O4g00<8S1Hg00=:S1If4g00>NS1Jg00>kS1K!tS'?HS1L!v@11!s%$!vk$MO1S1NO1S1O!uo%PO1S1QO1S1RO2S1SQ!sc01!s%-!w-&TO1S1UO1S1VO1S1WO1!s>%XO2S1Yg00?fS1ZQ!s%7g00@ES1[!sW%\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bg00@dS1cQ1Jp,!tf3!tl+!tc&dO1S1e!s2%fO1S1gO1S1hO2S1ig00AAS1j!sh'!sY&k!s6$!si,lO2S1mO2S1nO5g00A^S1o!wR%2spf7O3g00C3S1p!y\%CMS1qf8g00DNS1rQ15!sw$eO1S1sg00E1S1tg00EMS1u!sD$sO2dO3O2g00F0S1vg00G4S1wf5!vb$3Q!t%$Q1qf9Q!sw,!{9$xQ1tQ!sm&x!sm&Q1vQ1JQ!v@7!ww%2!xb&yO1S1z!wn%O1S1{O2S1|Q!uc%}!vw7!s%A1!s%C!y/$~!t?'!s$/S20!s=7!sE,!s,&2O2O1S23!w;$HPS24g00HkS25g00IGS26Q1wf7O1!vl$IeS27!s7&Q1jQ!xJ&VO1S28O2S29O2O2Q24Q!sf$JAS2:!sN-WO1S2;O2S2<O1S2=g00J^S2>f8O1O2Q27Q!s2%Q2<!sn,Q26g00L=S2?f9!sN+!s2$Q!t>%f9Q!#3?G!~`&<f;f:O<Q!ua$MYS2@Q1I!{\:!s+/1!wZ4eO1S2A!vv1B!s,%C!w85D!t2:1Q!sT7E!t`=!s/$!t7%!s^5Fg00NZ!ux=O6S2G!vE1g00OkS2Hg00PHS2I!sV$O1!tO$7O1S2JO2S2Kf<f;O;!vU%QgS2L!w9M=f<g00S8S2Mf;O1g00TRS2N!s2&UjS2O!s2&WBS2Pf;O1O?Q24Q!tk$XZS2Qg00Y8S2Rf;O1Q2R!tr&O3!sL%Q!sG$ZRS2S!sG%S!sG,!sD$Q2I!s?%!uT'O3O2O2!{<$[oS2TQ1>Q1>!uT%\IS2UQ1Ip,3RNGg00]QS2Vp,2fxf@Q1rQ1<!x:<!wj,!w|5yO1S2!{k$X!wu'YO1S2ZO1S2[!x>9\Q1tO3S2]f>g00^RS2^O5Q!t\'0g00_eS2_f=O1f>Q2^O5O4!v2+Q2?f=O1Q26O3S2`!#5N+1!#5N,yO1!t2&aO2S2bQ1v!s>$!#7U$2cO3S2d!#=G$!v=%aDS2eQ2`O1!t7&1=Q!s]$p,1SO1O3S2f!s@,!t<2M!t<+gO2S2hQ1vg00a]S2ip,1pf>O2!xE-!sf2s!sa&jO2S2k!sa%bmS2lf>!vN$3!tE<1Q1dO1S2m!tM+n!#8#$26!u$%o!sa<3!sY+pO2S2qg00d<S2r!tB$3!sZ9!xd%!|K$sO1S2t!sj+u!#9F?!~9%!sY$vO1S2w!xu'xO2S2y!#9A$2zQ22O2S2{O1S2|O3S2}!{3%O2O2!wp&16Q15O1S2~!|S%e\S30g00f<S31!yN$gCS32Q2~Q2pQ!s/&a!s/'g!s/'j!s/'n!s/'ug00gcS33Q2~O1S34O3!s$,S35!|a$hCS36O3S37!v>,2f1O2S38Q1qfB!s2%9O3!t}%i201rpB1120!u<%i211RpB0121O2f0Q!#7K$2DQ2EQ2FQ!#4q2Q2Kf>f=O;Q24Q!#4HN@f?Q2Mf>O1Q2N!s,%O!s,%P!xN$?!|Z-R!s?%!#4&5Q2S!sB%!#3}6>!#3}6!tvSAf@Q2Mf?!tv%!s,$O!s,%Pf?!tv4?!tv>?!tv;?!tv5Q!#5n,Q!#5i,!#4-'DQ2]fBQ!#4B0Q2_fAO1!s>&!#4=1A!#4=&3:Q!#3],Q2eQ3:!#3X$!#3D-2h!}[$!~z%B!~z3!~b$Q2lfB!~],!~$/2qQ2r!sC$3Q!|262~Q!z_+!zV%Ff1O2!zS'!zN/!zI/!w}NCfBQ2M!uk%N!s,%O!s,%PfA!w}4B!w}>B!w};B!w}7!s{-C!s{>C!s{;C!s{3!xxDHQ2]fF!xx6EO1!s>&!xx2E!xx+;!xx4;!xxBF!xx<F!xx?F!xxMJ!xxF!w&+E!w&>F!w&;F!w&5!s]-G!s];G!s]1!w_DLQ2]fJ!w_6IO1!s>&!w_2I!w_+<!w_4<!w_BJ!w_<J!w_?J!w_MN!w_MS!uA%!vd7J!vd1g00hc!#9XCLfKf=!#JX&ihS3=!sY/fL!sR'fKO8!sK%k3S3>Q1I!sB%fK!w0$g00l=S3?fK!vk$g00mTS3@!sM'p!sM,n]S3A!tY+fL!v]$g00odS3B!sz%g010hS3C!vx%3BfLg0120S3Dp,1pO1Q2KO3!w/$e!ve$A!sr&0O1g013=S3EQ1@O1S3FO3O1S3G!sP+!w1$1Q!s?%!#=>&21x!w;$!wo+!s$%!tK$!v,1M!v,+L!v,$Q!v$%!s=$fL!z2%3?fL!yh%!uv%M!sV&!sC%!uq-M!uV+!sf$Q!ug-MQ!ub4!u;/O!u;4!u65!|SDQQ2]fO!|S6NO1!s>&!|S2N!|S+H!|S4H!|SBO!|S<O!|S?O!|SMS!|SF!x=2O!x=+N!x=/P!x=$O!x=+O!x=/P!uE&!x=4P!x++P!x=3P!x=AR!x=H!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!z%DUQ2]fS!z%6RO1!s>&!z%2R!z%+I!z%4I!z%BS!z%<S!z%?S!z%MW!z%G!ws$S!ws$R!ws+S!ws/T!t}&!ws4T!wb+T!ws3T!wsAV!wsF!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!yJDYQ2]fW!yJ6VO1!s>&!yJ2V!yJ+J!yJ4J!yJBW!yJ<W!yJ?W!yJM[!yJG!u;&!w^'X!tj&!w^4X!wM+X!w^3X!w^AZ!w^D!tK'Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!y%D]Q2]f[!y%6ZO1!s>&!y%2Z!y%+K!y%4K!y%B[!y%<[!y%?[!y%M_!y%G!wR$[!t`$Z!wR5\!wA+\!wR3\!wRA^!wRB!t61]!s}+]!t63]!t6A_!t6>!x`DaQ2]f_!x`6^O1!s>&!x`2^!x`+L!x`4L!x`B_!x`<_!x`?_!x`Mc!x`G!w=-_!w++`!w=3`!w=Ab!w=@!sh$a!sy3a!syAc!sy<!x6DeQ2]fc!x66bO1!s>&!x62b!x6+M!x64M!x6Bc!x6<c!x6?c!x6Mg!x6GBfc!w$3d!w$Af!w$>!sf$e!sfAg!sf:!wfDiQ2]fg!wf6fO1!s>&!wf2f!wf+N!wf4N!wfBg!wf<g!wf?g!wfMk!wfIg!vmAj!vm:fV!#^oOjfiQ2MfhO1Q2N!s,%O!s,%Pfh!#^o%g013_S3OQ1Ifjg014bS3P!ti&!#kw'ZQ1[O1g015jS3Q!wO$Mfi!#zf$17<S3R!s:/O7!yK$!sy+8NS3S!sy'kQ1\Q!sj&N!sV%Q!se&N!se99TS3T!se7O!se1O!se-g01:ZS3U!sj';eS3V!sj%!vI&1SQ2P!sX$6!sV%<kS3W!sV$!sH$!sD'4!sD%>4S3X!sA23!sA%?PS3Y!w[Mkfj!sg'<g01@eS3Z!sK$!v^&!u~&!uF&!sQ'5!z:,!#5LEnQ2]fl!|d6kO1!s>&!|d2k!|d+[!|d4[!|dBl!|d<l!|d?l!|dMp!|dG!yG$lQ!z|;!yL'Mfk!yL/!s5&!z3/mQ!zm;l!zm1l!s`6!zh:!s`0O!s`0U!s`&!z^7l!z^&Q!zY%m!z>+l!zY&Q3X!s<2!#8@$!zONnfm!sb'<Q!zJ-l!zJ%!s,$!u$$!sL'!zJ2!us'n!vU<m!vU1m!vU3n!vU<!s`0O!s`0U!s`&!vU7m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}wNrQ2]fp!}w6oO1!s>&!}w2o!}w+\!}w4\!}wBp!}w<p!}w?p!}wMt!}wLp!y\<o!y\1o!y\3q!y\<p!y\1p!y\3q!y\9p!y\1q!yF+p!y\-!s<1!y\Trfq!sb'!y\0p!y\%!s,$!u$$!sL'5!}17r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|MLvQ2]ft!|M6sO1!s>&!|M2s!|M+]!|M4]!|MBt!|M<t!|M?t!|MMx!|MLt!xx<s!xx1s!xx3u!xx9t!xx1u!xb+t!xx-!s<1!xxTvfu!sb'!xx0t!xx%!s,$O!s,%!sL%5!{i0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$O!s,%!sL%5!{,JzQ2]fx!{,6wO1!s>&!{,2w!{,+^!{,4^!{,Bx!{,<x!{,?x!{,M|!{,G!x<$x!x<9w!x<1y!w~+x!x<-!s<1!x<Tzfy!sb'!x<0x!x<%!s,$O!s,%!sL%5!zI-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$O!s,%!sL%5!yyH~Q2]f|!yy6{O1!s>&!yy2{!yy+_!yy4_!yyB|!yy<|!yy?|!yyLp+01A!y|G!wo$|!wY+{!wo-}!s<+|!woW~f}!sb'!wo0|!wo%!s,$O!s,%!sL%5!yT+Xf~!tJ+}!tJVp+01@f~!se'!tM0}!tM%!s,$O!s,%!sL%5!y<Ep+01CQ2]!v|$!yB5!tE$O1!sD,!yH1!sE&!yK&`!yK4`!yKA!s}$!yN;!sC%!yQ=!sF'!yTME!yTGX!s~$!wr'!uW&!wuXCp+01B!sk&A!w{2!s:&Q2N!s0+O!s0+!sX+5!yT&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!yNGG!yN&E!yN9D!yN%E!yN:D!yN+a!yN4a!yNEE!yN?E!yNBE!yNPI!yNG!wiQF!v8&P!v$&!$5C%1B7S3b!sG$!ux$!sz&!s6+Q3Ag01CNS3c!t1@!t#&EO1O8!wp$!si%!{+%B!s3$Q!$e7%Q1DO2S3dQ1D!#c33p+01H!#r1@!yo1F!yo+F!yo+F!yo+F!yoKK!yo&I!yo9H!yo%I!yo:H!yo+e!yo4e!yoEI!yo?I!yoBI!yoPM!yoC!s@%f0Q!y'%H!y'2!$-3%3AQ!x~IH!x~'J!sd%!x~-IQ!xq=K!#w|B!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#t7>!zQ1J!zQ+J!zQ+J!zQ+J!zQKO!zQ&M!zQ9L!zQ%M!zQ:L!zQ+f!zQ4f!zQEM!zQ?M!zQBM!zQPQ!zQK!xb,L!xbRL!xb'!w\$M!xb/M!xb>O!#ysB!tNKM!tN'!xz$N!tN/N!tN>P!#vF<!z01N!z0+N!z0+N!z0+N!z0KS!z0&Q!z09P!z0%Q!z0:P!z0+g!z04g!z0EQ!z0?Q!z0BQ!z0PU!#5[L!xPKO!xP'Q!v%%!xP-Q!xP>S!#{pAp+01R!sf>T!#{p:!y61R!y6+R!y6+R!y6+R!y6KW!y6&U!y69T!y6%U!y6:T!y6+h!y64h!y6EU!y6?U!y6BU!y6PY!y6M!wh$T!wh>W!whIU!wh+U!wh+U!wh+UO1O5g01D`!#CyB!%%%'ra!#D--,2HHO<!v=$4Q25Q1D!sD$O2Q25!sN&!$wq'~O1S3iO2S3jO2S3kO2S3l!sa,26p,1SO2S3m!sp$!%#@8!$vP'!$LE$!s$-S3nO2S3oQ!t,%pO2S3q!t,'7Q26!#vr'O2S3r!t2%!#w-+2HQ1k!$Z0,2S3sO2!ss&tO2S3u!tz/!#ln'!ua$!sp$!s7&Q!s^+O2S3v!s[1T!s[3T!tM1S!tM-w!sm-x!sm1D!sm3!$',,!s[,y!s[1V!s[3!s7&!w&4TO1S3z!vr%{O1S3|O1S3}!t$-~!t$/g01F;S40!yE$!t--!s8+Q1Jg01GAS41g01GaS42Q2Qg01HAQ2P!uh'1O2S43O1S44g01I\!sA/S45O2S46O2S47!tT'48!tQ/K9S49!tQ-7!tQ$!s8'!#h/$g01L>!tA3:O2S4;!s{+<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!#6D%lQ4C!#55F\!#55%Z!#558Y!#55$Z!#559Y!#55&4D!#5524D!#55DZ!#55>Z!#55AZ!#55O^!#PkF!vS%4Q3qQ4B!v\G`!v\&^!v\9]!v\%^!v\:]!v\+E!v\4E!v\E^!v\?^!v\B^!v\Pb!v\G!vS%4Q3uQ4A!v\Gd!v\&b!v\9a!v\%b!v\:a!v\+F!v\4F!v\Eb!v\?b!v\Bb!v\Pf!v\G!vS%4Q3vQ4@!v\Gh!v\&f!v\9e!v\%f!v\:e!v\+G!v\4G!v\Ef!v\?f!v\Bf!v\Pj!v\G!vS%4Q3xQ4?!v\Gl!v\&j!v\9i!v\%j!v\:i!v\+!$d<34H!v\Ej!v\?j!v\Bj!v\Pn!v\G!vS%4Q3yQ4>!v\F20!v\&n!v\9m!v\%n!v\:m!v\+!$`o34I!v\En!v\?n!v\Bn!v\O22!v\G!vS%4Q3~Q4=!v\G4!v\%22!v\821!v\$!sD&!v\421!v\+!$^%34J!v\D22!v\>22!v\A22!v\P6!v\G!vS%4Q48Q4<!v\G8!v\&6!v\95!v\%6!v\:5!v\+!$[\34K!v\E6!v\?6!v\B6!v\P:!v\F!vS$g01MW!#M:d5Q26Q1E!#GI%EQ1DO2O2g01Nk!t'i!sN'O2S4LQ25!s6'Q1L!%JO$4MO2S4N!tC$PC!tC]A!tC'g01QYS4OQ3d!#O\71Q1NO1S4PO1S4QO2S4RO2S4S!tP$Rl!tPU!%A;<2vO1S4TO!#P#24U!u',S4V!#n]$THS4W!#mP'4UO2S4X!s-&Y!|;$Wp!${r$UYS4ZO2S4[!s=%!#PB+3sO2S4\!s='!#Og-S4]!s='!#OI&3wO2S4^!s='!#Nq-S4_!s='!#NS%g01V]S4`O2S4aQ4W!#Md,!#Lu$bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4!xo$i!sz$YQ4h!~RG@!~R&>!~R9=!~R%>!~R:!%Cy'4j!~R4j!~RE>!~R?>!~RB>!~RPB!~RG!vS%4Q4[Q4g!v\GD!v\&B!v\9A!v\%B!v\:!%:@'4k!v\4k!v\EB!v\?B!v\BB!v\P!%:LF!vS&4Q4\Q4f!v\GH!v\&F!v\9E!v\%F!v\:!%7|'4l!v\4l!v\EF!v\?F!v\BF!v\P!%80F!vS&4Q4]Q4e!v\GL!v\&J!v\9I!v\%J!v\:!%6y'4m!v\4m!v\EJ!v\?J!v\BJ!v\P!%7,F!vS&4Q4^Q4d!v\GP!v\&N!v\9M!v\%N!v\:M!v\+n!v\4n!v\EN!v\?N!v\BN!v\PR!v\G!vS%4Q4_Q4c!v\GT!v\&R!v\9Q!v\%R!v\:Q!v\+o!v\4o!v\ER!v\?R!v\BR!v\PV!v\G!vS%4Q4aQ4b!v\GX!v\&V!v\9U!v\%V!v\:U!v\+p!v\4p!v\EV!v\?V!v\BV!v\PZ!v\GaQ4b!uM$Q!%p_<!#CQ$+02X!%@}%1WeS4!t2$Y!uh$g01Y<S4rQ1I!s;$p,1SQ4!$}p%!s=,!#CJ/!sB4S!sB>!#CT,!sB4!#CY,!sB4!#k3&4`!sB%2!$Qh$5!#C_+f1O2S4s!#j\$!%Wa%4tQ47O2S4u!#o&$f2O2S4vg01ZIS4w!t,&^f4f3O4!v}%S4x!w-+000i234len'!w<$3i242P!s2%4!vL%[US4y!tu+!$5`'EO2S4zQ1K!w9%O2S4{O!sY&\eS4|!w9,!uA-9!uA0}!s:$tQ4;O2S4~Q!tg1!t_%!tY/^AS50!we5!zC$!s?+!$sW/!s?-!#GF/3!#rP%4:O2S51!sK&Z!#l~,4:!zM'!{$,!s$3!}xG]!}x&[!}x9Z!}x%[!}x:!%/f'52!}x352!}xE[!}x?[!}xB[!}xP!%/rF!}>%!$pV%!{b+\!}99\!}9>\!}9>\!}9>\!}9>\!}9;4sQ4uQ4vQ!|]+a!|]053!zt>Q!|J+\Q4zQ!|2&Q!|,%\!|,/4}Q4~Q!ssA!ze%\!{d;\!{d;\!{d3!{Y+]!{YT!vQ-]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$14!x$H]!x$5]!x$64!x$E]!x$;]!x$;]!x$<^!x$P!#4YFa!#4Y%_!#4Y8^!#4Y$_!#4Y9!%7_'55!#4Y35!#4YD_!#4Y>_!#4YA_!#4YO!%7kF!ys+_!{J9`!{J>`!{J>`!{J>`!{J>`!{JMe!{J16!{JH`!{J5`!{J66!{JE`!{J;`!{J;`!{J<a!{JR!vO-a!wg>a!wg>a!wg>a!wg>a!wgMf!wg17!wgHa!wg5a!wg67!wgEa!wg;a!wg;a!wg<b!wgN!#41Fe!#41%c!#418b!#41$c!#419!%?Z'58!#4138!#41Dc!#41>c!#41Ac!#41Og!#41Nc!{1>d!{1>d!{1>d!{1>d!{1Mi!{119!{1Hd!{15d!{169!{1Ed!{1;d!{1;d!{1<e!{1P!vM-e!wI>e!wI>e!wI>e!wIMj!wI1:!wIHe!wI5e!wI6:!wIEe!wI;e!wI;e!wI<f!wIL!#3RFi!#3R%g!#3R8f!#3R$g!#3R9!%GF'5!%xX35;!#3RDg!#3R>g!#3RAg!#3ROk!#3RNg!zk>h!zk>h!zk>h!zkMm!zk1<!zkHh!zk5h!zk6<!zkEh!zk;h!zk;h!zk<i!zkN!vK-i!w'>i!w'>i!w'Mn!w'1=!w'Hi!w'5i!w'6=!w'Ei!w';i!w';i!w'<j!w'J!~nGm!~n&k!~n9j!~n%k!~n:j!~n+>!~n4>!~nEk!~n?k!~nBk!~nPo!~nOk!zM>l!zM>l!zML31!zM1?!zMHl!zM5l!zM6?!zMEl!zM;l!zM;l!zM<m!zML!vI-m!ve>m!veM2!ve1@!veHm!ve5m!ve6@!veEm!ve;m!ve;m!ve<n!veH!~2F31!~2&o!~29n!~2%o!~2:n!~2+A!~24A!~2Eo!~2?o!~2Bo!~2O33!~2Oo!z/=30!z/M5!z/1B!z/G30!z/430!z/6B!z/D30!z/:30!z/:30!z/;31!z/J!vG-1!vGM6!vG1C!vGH1!vG51!vG6C!vGE1!vG;1!vG;1!vG<2!vGF!}NG5!}N%33!}N832!}N$!sD&!}N432!}N+!$]$35!$]$D33!}N>33!}NA!sF$!}NM7!}NN33!yiM9!yi1E!yiH4!yi54!yi6E!yiE4!yi;4!yi;4!yi<5!yiFg01_U!#3}&g01`og01aJ!s8'!}Q$g01b\!s83cj!s\-doQ32g01fES5Fg01gIg01hMQ1<g01i!y+$Q33Q5FO1O3!vD$g01j@!sw%1g01kY!s2&!td%fIO3!y]&H!t5-m1S5GQ1bg01nAS5HO5!sF-Q5H!sA%oQS5I!%9K&!sF+6Q!sa$Q!s\16!s\%Q5IO!$t}F3:!|l&8!|l97!|l%8!|l:7!|l+!$Q235!$Q2D38!|l?8!|lB8!|lP<!|lF!vc+8!vy89!vy-!w1%!&uz5!vr$!vG&!s_';Q1JQ!$r~12mO1S5KO1O1S5LO1O2S5MQ1b!$M''5!siB;O1S5NO1S5OO1S5PO2S5QQ1b!$t;,!sE%RO2S5S!svD!s%%UO1S5TO1S5!s0$!$0h$2S5W!t$1!u=,tO1S5XO1S5Y!uB%ZO2S5[!t=G1Q3!&rk'!t4%\!t48!$MI$8O1S5]O1S5^!sW,_!t6I!w3%`!t9/a!vI2VO1S5bO2S5c!sz@!wr$!sh$d!sh-3}O2S5e!s`@3|!s`'f!vk:1MO1S5gO1S5hO1S5iO1S5jO2S5k!t$@2!wF$lO1S5mO2S5n!t-5g!wc%oO2S5p!ss;xO2S5q!xX;!&r#'S5rO2S5s!tb=3{!u_%t!u_;!&la&!$R_32S5u!s~;hO2S5v!sy$LQ20O1S5w!sR:!wV%x!tM;!tP%P!tH/S5yO2S5z!sw:26O2S5{!tK&1!|0$|!sR:!v=%}!tK%!&{]95g!ui/~!&i/$60!&i/$61!t$;bO2S62!|4:!#3T$!sz&63!yI>;O1S64O2S65Q1bQ2y!sR=!yr$66O2S67!ut'1!s%Q!&|Y@!s$%S68!uj;oO2S69Q1bp,1!#4u:5ZO2S6:!to$i!~rF5]O1S6;!tL&2S6<!#4$=Q!tu/=O2S6>!tU;RO2S6?!z5>!sr0@O2S6A!#3u@l!sQ%BO2S6C!t#;!'&2+6DO2S6E!{+;xO2S6FQ1bQ5~!tF>PO1S6GO2S6H!tA-!tS%I!t~Ai!tU%JO2S6K!sc/!s8$L!sc:!u,%M!wK:2WO1S6N!wt,O!tR>f!sI%P!sr-5!|k$Q!w{;jO2S6R!sV$|!#>--!s|-5Y!s|%S!uH/!v?$T!%|j0!s$M!#B{F?!#B{%=!#B{8<!#B{$=!#B{9<!#B{&6U!#B{26U!#B{D=!#B{>=!wQ$!#B{<=!#B{OA!#B{N=Q!#A_>>Q!#A<$!#A$3>Q!#@S$!#@&3>Q!#?^$!#?33>Q!#>d$!#>P3>Q!#>;$!#>/3>Q!#=r$!#=F3>Q!#='$!#<j3>Q!#<_$!#<<3>Q!#<+$!#;U3>Q!#;J$!#;B3>Q!#;7$!#:b3>Q!#:W$!#:O3>Q!#:D$!#9f3>Q!#9[$!#9;3>Q!#9$9>Q!#8m$!#7m3>Q!#7b:>Q!#7W9>Q!#75$!#6e3>Q!#6Z$!#623>Q!#5r$!#5O3>Q!#5D9>Q!#51$!#4}3>Q!#4e$!#4Y3>Q!#4N$!#4'3>Q!#3s$!#3g3>Q!#3\6>Q!#3L$!#3@^!t3-?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V<?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V8?!{Vb!#;nF!%op%3!%op83!%op$3!%op93!%op'6V!#;n3V!#;nD!%op>3!%opA3!%opO3E!#;nNA!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x<B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x8B!~xd!t1-C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;<C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;8C!{;`!#;3F!%}U%3!%}U83!%}U$3!%}U93!%}U'6W!#;33W!#;3D!%}U>3!%}UA3!%}UO3I!#;3NE!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~]<F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~]8F!~]b!t/-G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx<G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx8G!zx^!#:UF!&2;%3!&2;83!&2;$3!&2;93!&2;'6X!#:U3X!#:UD!&2;>3!&2;A3!&2;O3M!#:UNI!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B<J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B8J!~B`!t,-K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]<K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]8K!z]\!#9wF!&=a%3!&=a83!&=a$3!&=a93!&=a'6Y!#9w3Y!#9wD!&=a>3!&=aA3!&=aO3Q!#9wNM!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#<N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#8N!~#^!t'-O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB<O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB8O!zBZ!#9AF!&Hr%3!&Hr83!&Hr$3!&Hr93!&Hr'6Z!#9A3Z!#9AD!&Hr>3!&HrA3!&HrO3U!#9ANQ!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d<R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d8R!}d\!t%-S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#<S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#8S!z#X!#8cF!&TG%3!&TG83!&TG$3!&TG93!&TG'6!'H<36[!#8cD!&TG>3!&TGA3!&TGO3Y!#8cNU!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I<V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I8V!}IZ!t#-W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd<W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd8W!ydV!#8,F[!#8,%Y!#8,8X!#8,$Y!#8,9X!#8,'!'NJ36\!#8,DY!#8,>Y!#8,AY!#8,O]!#8,NY!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-<Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-8Z!}-X!s}-[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI<[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI8[!yIT!#7OF_!#7O%]!#7O8\!#7O$]!#7O9\!#7O'!'UL36]!#7OD]!#7O>]!#7OA]!#7OOa!#7ON]!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k<^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k8^!|kV!s{-_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-<_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-8_!y-R!#6qFc!#6q%a!#6q8`!#6q$a!#6q9`!#6q'!']836^!#6qDa!#6q>a!#6qAa!#6qOe!#6qNa!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P<b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P8b!|PT!sy-c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk<c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk8c!xkP!#6;Fg!#6;%e!#6;8d!#6;$e!#6;9d!#6;'!'eR36_!#6;De!#6;>e!#6;Ae!#6;Oi!#6;Ne!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5<f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|58f!|5R!sw-g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP<g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP8g!xPN!#5]Fk!#5]%i!#5]8h!#5]$i!#5]9h!#5]'!'md36!'mdD3i!#5]>i!#5]Ai!#5]Om!#5]Ni!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r<j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r8j!{rP!su-k!x5;k!x5;k!x5;k!x5;k!x5;k!x5<k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x58k!x5L!#5#Fo!#5#%m!#5#8l!#5#$m!#5#9l!#5#'!'u=36!'u=D3m!#5#>m!#5#Am!#5#N41!#5#Nm!{W;n!{W;n!{W;n!{W;n!{W;n!{W<n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W8n!{WN!ss-o!wr;o!wr;o!wr;o!wr;o!wr<o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr8o!wrJ!#4IE43!#4I$41!#4I740O1!sD,!#4I340!#4I'b!#4I3b!#4IC41!#4I=41!#4I@41!#4IO5!#4IM41!{<:42!{<:42!{<:42!{<:42!{<;42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<742!{<L!sq-3!wW;3!wW;3!wW;3!wW<3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW83!wWH!#3kF7!#3k%5!#3k84!#3k$5!#3k94!#3k'c!#3k3c!#3kD5!#3k>5!#3kA5!#3kO9!#3kN5!zy;6!zy;6!zy;6!zy<6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy86!zyJ!so-7!w<;7!w<;7!w<<7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<87!w<F!#35F;!#35%9!#3588!#35$9!#3598!#35'd!#353d!#35D9!#35>9!#35A9!#35O=!#35N9!z^;:!z^;:!z^<:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^8:!z^H!sm-;!vy;;!vy<;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy8;!vyD!~WG!%y[%4!%y[84!%y[$4!%y[94!%y[+!+HD36!+HDD4!%y[>4!%y[A4!%y[O4!%y[N4=!zC;!%t~;4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~74!%t~D!sk0!%p-;4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-74!%p-B!}yG!%of%4!%of84!%of$4!%of94!%of+!+Kl36!+KlD4!%of>4!%ofA4!%ofO4!%ofN4A!z$<!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k674!%k6B!si0!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=74!%f=@!}BG!%eu%4!%eu84!%eu$4!%eu94!%eu+!+N~36!+N~D4!%eu>4!%euA4!%euO4!%euN4E!yd;!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD74!%aD@!sg0!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K74!%\K>!|cG!%\'%4!%\'84!%\'$4!%\'94!%\'+!+RS36!+RSD4!%\'>4!%\'A4!%\'O4!%\'N4I!yI;!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR74!%WR>!se0!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY74!%RY<!|,G!%R9%4!%R984!%R9$4!%R994!%R9+i!|,4i!|,E!%R9>4!%R9A4!%R9O4!%R9N4M!y-;!%M`:4!%M`:4!%M`:4!%M`:4!%M`:4!%M`:4!%M`74!%M`<!sc0!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg74!%Hg:!{OG!%HG%4!%HG84!%HG$4!%HG94!%HG+!+1-36!+1-D4!%HG>4!%HGA4!%HGO4!%HGN4Q!xk;!%Cn:4!%Cn:4!%Cn:4!%Cn:4!%Cn:4!%Cn74!%Cn:!sa0!%>u:4!%>u:4!%>u:4!%>u:4!%>u:4!%>u74!%>u8!zqG!%>U%4!%>U84!%>U$4!%>U94!%>U+!+5C36!+5CD4!%>U>4!%>UA4!%>UO4!%>UN4U!xP;!%9|:4!%9|:4!%9|:4!%9|:4!%9|74!%9|8!s_0!%5':4!%5':4!%5':4!%5':4!%5'74!%5'6!z;G!%4c%4!%4c84!%4c$4!%4c94!%4c+!+8z36!+8zD4!%4c>4!%4cA4!%4cO4!%4cN4Y!x5;!%02:4!%02:4!%02:4!%0274!%026!s]0!%'9:4!%'9:4!%'9:4!%'974!%'94!y]G!%&q%4!%&q84!%&q$4!%&q94!%&q+!+;{36!+;{D4!%&q>4!%&qA4!%&qO4!%&qN4]!wr;!$~@:4!$~@:4!$~@74!$~@4!s[0!$yG:4!$yG:4!$yG74!$yG2!y#G!$y#%4!$y#84!$y#$4!$y#94!$y#+!+>F36!+>FD4!$y#>4!$y#A4!$y#O4!$y#N4a!wW;!$tN:4!$tN74!$tN2!sY0!$oU:4!$oU74!$oU0!xIG!$o5%4!$o584!$o5$4!$o594!$o5+!+@336!+@3D4!$o5>4!$o5A4!$o5O4!$o5N4e!w<;!$j\74!$j\0!sW0!$ec74!$ec-!wkG!$eC%4!$eC84!$eC$4!$eC94!$eC+!+AB36p!wkE!$eC>4!$eCA4!$eCO4!$eCN4i!vy8!$`j-g020]p!+Ae%g022!,?u&!+_9L!+^^'HO<O!-]G%g023DS6qp,1!'4t%6r!w#$g023d!sp&3HWF!xz%2!-t2&5OO1S6sO1S6t!,/t-Q25!s5,!'+13!s%$6!,&q$1O1S6u!s,%v!'#I$wO2g0253!tE;3O!-_@-!/'4$!/#9+!+bi'9O1S6!uA$yO2!sy$6B!sy726Q4!{J$7Q45!sf-:O1S6zO2S6{!sf&7P!w3^Q1[!-'<'1tg028gS6|g029CS6}g029nS6~!sL-!uP&6!uj'O2S70g02:FS71g02:kS72Q2QQ6~Q41Q27g02;JS73Q1[Q26g02;lS7!'K5$6O2S75!tN,!vd&!sD%!t--6O<Q33g02<FS77O1g02=2S78Q!s3'RS79Q2Q!s3$>0S7:!s3+NS7;g02?2S7<!s;'?]S7=g02@<S7>Q7>g02@\S7?g02A<S7@!z8%AgS7A!tu,Bg02BJS7CQ!s<%!tm-DO4g02C1S7EO7g02CQQ!t;&Q7?O2S7Fg02D3f0f2Q74Q30g02DeS7GO2S7HQ1p!s9%EEf0f2O2Q7GO3dg02F1!tM%f1O3O4S7Ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q70f0i287__arith!s<$8O4i297liafas!sO%9Q1tQ6|Q6}Q6~!wT,ZQ1bO1S7J!xa%!wd'1L!-}?$7KO2S7LQ71Q!x_1Q73!xA56Q7JQ7K!xJ&7KO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q7;!vg,=Q!wr$Q7?Q!wh$Q7DQ!wS+!sv$4Q7EO7Q7FQ7I!v@%!v4%!v''Lf0!ux'!um%O@g02FPg02GWS7Mg02H3S7N!w;$QO2S7OQ1[g02HSQ4U!|f%2sp!|k1O6S7Pg02IfS7Q!s`%Q26Q26O4S7RO4Q7MQ7O!v-+7PQ7RO4O2!#6@$!/=V,p+052!#8K-1qp+053!/&;%5|!/%~$7S!/%~$6EO1S7T!sW=1L!'Ik$7U!s_&V!s_$p,!/-%$!s];6x!sU&W!/'6%iO1S7X!t6@5]O1S7Y!s_&Z!to&>O1S7[!s_=4M!sW&\!sW&AO1S7]!uHAdO1S7^!s_&_!tq&}O1S7`!s_@2vO1S7a!s_&b!//%%yO1S7c!s_=7K!sW&d!t8&|O1S7e!t8>k!sW&f!sW&SO1S7gO3!uG<NO1S7h!s\&i!tf&2O1S7j!/%i&!s$,!#@PE5!'_<%5!'_<85!'_<$5!'_<95!'_<'7!#^U37!#^UD5!'_<>5!'_<A5!'_<O5!'_<F!w;/5Q!|I$!|A76Q!|'B6Q!{u$!{m76Q!{W$!{O76Q!{A$!{976Q!z{$!zs76Q!z]$!zU76Q!zG$!z?76Q!z1$!z%46Q!yk$!yc9!si17!u|C7!u|=7!u|=7!u|=7!u|=7!u|=7!u|=7!u|:7!u|;!|_G9!|_&7!|_96!|_%7!|_:6!|_+!#`y37!#`yD57!|_?7!|_B7!|_P;!|_R9!yFC:!yF=:!yF=:!yF=:!yF=:!yF=:!yF=:!yF::!yF=!sg1;!uY=;!uY=;!uY=;!uY=;!uY=;!uY=;!uY:;!uY9!{wG=!{w&;!{w9:!{w%;!{w::!{w+!#c;37!#c;D5;!{w?;!{wB;!{wP?!{wR=!x{=>!x{=>!x{=>!x{=>!x{=>!x{=>!x{:>!x{;!se1?!u<=?!u<=?!u<=?!u<=?!u<=?!u<:?!u<7!{7GA!{7&?!{79>!{7%?!{7:>!{7+!#eK37!#eKD5?!{7??!{7B?!{7PC!{7RA!x^=B!x^=B!x^=B!x^=B!x^=B!x^:B!x^9!sc1C!tw=C!tw=C!tw=C!tw=C!tw:C!tw5!zUGE!zU&C!zU9B!zU%C!zU:B!zU+!#gW37!#gWD5C!zU?C!zUBC!zUPG!zURE!xA=F!xA=F!xA=F!xA=F!xA:F!xA7!sa1G!tZ=G!tZ=G!tZ=G!tZ:G!tZ3!ysGI!ys&G!ys9F!ys%G!ys:F!ys+!#i_37!#i_D5G!ys?G!ysBG!ysPK!ysRI!w|=J!w|=J!w|=J!w|:J!w|5!s_1K!t==K!t==K!t=:K!t=1!y9GM!y9&K!y99J!y9%K!y9:J!y9+q!y94q!y9EK!y9?K!y9BK!y9PO!y9RM!w_=N!w_=N!w_:N!w_3!s]1O!sx=O!sx:O!sx/!xWGQ!xW&O!xW9N!xW%O!xW:!/I#'7r!xW4r!xWEO!xW?O!xWBO!xWPS!xWRQ!wB=R!wB:R!wB1!s[1S!s[:S!s[,!wuGU!wu&S!wu9R!wu%S!wu:!/Fs'7s!wu4s!wuES!wu?S!wuBS!wuPW!wuRU!v}:V!v}-4VQ!,VPP5Z!w4&X!w49W!w4%X!w4:W!w4+t!w44t!w4EX!w4?X!w4BX!w4P\!w4F!,VPS5^!v\&\!v\9[!v\%\!v\:[!v\+u!v\4u!v\E\!v\?\!v\B\!v\P`!v\G!,VPR5b!v\&`!v\9_!v\%`!v\:_!v\+v!v\4v!v\E`!v\?`!v\B`!v\Pd!v\G!,VPR5f!v\&d!v\9c!v\%d!v\:c!v\+w!v\4w!v\Ed!v\?d!v\Bd!v\Ph!v\G!,VPR5j!v\&h!v\9g!v\%h!v\:g!v\+x!v\4x!v\Eh!v\?h!v\Bh!v\Pl!v\G!,VPR5n!v\&l!v\9k!v\%l!v\:!/7H'7y!v\4y!v\El!v\?l!v\Bl!v\O60!v\G!,VPR62!v\%60!v\9o!v\$!sD&!v\5!/0,'7z!v\4z!v\D60!v\>60!v\A!sF$!v\M4!v\GaQ4bg02JF!v8$!$7E'+06!yZ$R!$<B,62Q6>Q1^!v#%61!-FW$2K!vk$3!sa/2p+05S!sa/3Q2yQ1bQ2>!sF$!sa&M7!tv$!sa/3p+05T!sa/4Q1iQ1b!+Zn'!s`$NL!sq&4O1!$2~%2Q!$1h2g02O]S7{Q2Qf1O2S7|Q!$6z+P;S7}!$1w6g02P_S7~!$2;8!$2R=g02QCS80!s1&fS81Q2Q!$77&kO2S82Q10Q1WO1O3S83O2g02RIS84g02S0S85!sP$3O2S86!$37'!$3l>86Q7CQ83!sS&O7Q3EQ7>O1Q!u6VQ!u1$Q!u+%!ty&~!ty%7O2Q84Q!tdQ7!td+O8!$5N:i2:4__x1!zQ$:!|t$!$?F$=f0O2Q27f0!0De1:Q3j!,Y4$Q27f1!-E'%!{K-:f0!y2&!#|'%mO2!$6X$i2;;!$9P%_de!$:4$;!#M_'!w|$SSS88Q64Q6q!yw/jQ1kQ64O2S89O2S8:O2!sE,!~++2QQ6qQ8:Q6{!xI$T[S8;!sN-!~9'5Q26Q!sj%7Q8:Q89!~,'!so,!tT25O1!sM$S8<!tI+5!tI5<!tI$Q!tD+5!tD4<!tD&<!tD+!#61F!+`=%6!+`=86!+`=$6!+`=96!+`='8=!#6128=!#61D!+`=>6!+`=A6!+`=O6!+`=G!wf77!wf&!wc+7!wc4!sR+8!x:+>!wu28!wu4>!wu&>!wu-!sz79!sz+?!sz29!sz4?!sz&?!u$+!xoE>!xo&<!xo9;!xo%<!xo:;!xo+@!xo4@!xoE<!xo?<!xoB<!xoP@!xoL!wD/;!wD&!wA2;!wA3!sW+<!wu+A!wS&A!wS&g02UlQ1wp+06!|&$>!s0&O2!tz&1vQ1K!sH-!s{+=!zB+O1Q1vg02W=S8B!sT1!sv-!tl%g02XN!s=&>O!+wg&!y@%;!s>/S8C!tz&CQ!$OD'YdS8D!v,3?!uT+E!sP$S8FQ2QQ!#6b&Z@S8G!sT,@!sT+HQ68O2f0O3i2<1z!w9$<g02Z^S8I!}'$!sn,f0Q6qQ8H!tY%3!sR%!$I6%8FO2Q8GQ8Eg02[<Q6zO1!t|$[ZQ8EQ6z!#>p%!$IW`BQ84!#=s%6z!$IWD!xp&zO2S8J!$Ib&!$I`%3O!w3-?!w3%Kf3O6!#3s&G!u-$8O2Q8K!wy$\=!#AT%A!#B7/!vj$Hf=!v#'HO2O8Q2TQ78!02m$8LQ8L!|4'?Q8LO1S8Mg02]GS8N!sz&BQ7cQ1bO4g02^GS8OQ8Lf0O2S8P!#^;$!x5$^iS8Qf0!z@/A!z@'3O2i2=2bs!w^$=!wC$_f!~l&!-1@%2g02`HS8R!#31/!-1]&g02`kS8S!sZ2O2Q!s:+!#yz%2Q30Q!sl2C!sl&!#51F!#tZ%6!#t<$S8T!#54,30Q1=f2Q1!0Us4!+bH'!0Ua-1Q2!$u8$!s$6S8!$LZ%8V!sv:!t#@!#QO%!s$<S8W!t,&Xn010!s#$20000!uR,!#7?4!#vh'8!'b}38!'b};3!#F`%aHS8Z!xh&G!wR&S8[Q26Q!-ft-!{?+!#vy$2!tl1!#8#6!#4b-G!#4b'G!#4b+!#8;5!wp$Q8[!wqC!s5'2Z!ve;!0Z9%8]!sq7!wu21Q!0[#98!$Ol%8_!ue2!#:%L!#yR9S8`!#:+,1!x=0!%Om'8aQ!#7=$!s>%EO1!#67%8MQ!~E+GQ7[Q1^O4Q!~@$g02aeS8bQ1^f!#;;$!#6T%fCQ26f0!#4<$!sg/F!sg1Q!sb$!}]&!}x$bbS8cg02cCS8dg02dKS8e!tL'g02eQS8f!}:$g02fUS8gQ2QQ32Q2!07H%2!u,$!s/&!-H7'!s=&w!{$'33Q2QO1!0WT&g02g2S8h!s0$h9S8ig02i<S8jO4S8kO3S8lg02j@S8mg02kHS8ng02lPS8og02mXS8pQ!0q99!s%Q7JO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99g02n`S9:Q!#>%$S9;Q1lO2S9<Q22!tl$[O1Q9:Q26O1O4S9=Q32Q!wk$ohS9>Q36g0310!sI'!sQ/?!sQ%Q8mQ99Q6=Q1^!sE/@!sE&9>Q7Gg031bS9A!sn7BQ33Q8dO1O3S9CO3S9DO3S9Eg032TS9F!y?'!xy%nQ6>p+03X!#=S$p-0Q!#UH4Q!#U9+Q!#U48!#RwW!#>&$!#R\'S9Gg033iS9H!s[7f3O6S9IO7S9J!#T>'9G!#Rc<!#R[$i2>4__p!#Ri$>S9K!uY&!#Bm&f0O2S9Lf!x=$M!s:&!s3$N!#R\-!s+$>S9Of0Q3pp,1Sp+04[O3!#?X,;!#A7i!$ch'3nO2S9P!#A:C!-xr$nO2!#A70S9Q!xD+!s%%!uo$!#Zo534MS9R!tM$!tz%f1Q!s612!s6'{Q2Qf2O2S9Sf2!sE'O4O4S9TO4S9U!y@Bg034kS9V!y\O!y#:4O6S9W!#\'A35OS9XQ!#Y6$9PO3S9Y!#E9+2!u@$Z!#[/+!tPQ5O6S9[!x?A!t=%!#[E-4P!}S%\!#Zh+!#\P,!|nn!$nr'2!s%O1!s%Q!$v0$!s$_S9]O2S9^Q84g0362S9_!vK$!#`F$MO2!u@&4UO2S9`O3S9a!#3:'b!wb;6O6S9cO7S9d!v{,!woQ5UO!,=g$!wl$8!#3qD?4__x!#?,$?!#3w$i2@4__p!s:%@i2A4__p!#>@$AS9e!}P2g036US9fQ24f!/#s%f0!~e&gQ!/;m'f3Q25Q9gQ4RO!#Wd'25Q9]Q1Kf2!vG$O2S9hf5O!sm'2!sm$!$yJ+!uR$!#`q-!#5A0?!#5G$!s+$@!s+$AS9if0Q4SQ25Q4Op,1SO2S9jQ3m!$p1&Sp+047p+04?O7!#5o5!#9PA!#e2V6Q84Q!~>+!#PF%=O2S9kO3S9l!y>+m!xkBlQ7CQ9Y!~h-!xY?Q!#98&f0!wj%!tB%!wo$oQ27Q9nQ9g!v~&12:f0!$^o$!v3/S9pO:Q2TQ!#PL-!#D7-HQ1vQ1Jg036oS9qQ!#C[$JQ!#CVUG!#CV4Q8hO3Q8iQ8jO4S9rQ9<O2!yz%!0&r'O4Q!#QS+Q!#QN%9qQ9r!#?X'2O3S9s!#Gb%=O2eQ!#Eb+Q8kQ9=O4eQ8cQ8dQ8lQ9?Q9DQ75!sy&9q!sJ$!sr'S9tQ9tO3eS9u!sn3?!sn1@Q9Cg0383S9v!sN+!#pW%6Q26f0Q!#X+$26Q!#X+&!#>,$!#W|&!#=Cgg039AS9wQ7B!#==B!tQ'Q26O3!#=@0Q6qQ26!}S&2HQ1xQ41Q1^O1S9x!~&%yO2g039hS9zQ26Q9y!u6K!#Bw[!uH-!#@?D!#oE/:!#:~${!|[D!#^S+26O!%,:&6{O2S9|!#@\2O3O6!#Yl$!|>B!z_'9O2!}M$O1!#Md%PO3Q!zi@@!yy1!#Gp'Q!zL5BO4eg03:KS9}!sV%O2O6!s$%g03:lS9~!sW/!#I3%=Q9EO3O4S:0eQ:0g03<3S:1!sh$!t/'HQ9rO3!sX'B!s/'!#Iw'?!ss,!#I`'O3S:2!s,%3f0O4Q!tL+HQ9rQ:!tA$4eQ:4g03=AS:5!#Rv%!#Rs%Q7SO2S:6!$v%66KQ7VO2S:7!1-4-:8!sM6WO2S:9Q7XO3S::!sG6ZO2S:;Q7[O3S:<!sG6\O2S:=Q7]O3S:>!sG6_O2S:?Q7`O3S:@!sG6bO2S:AQ7cO3S:B!sG6dO2S:CQ7eO3S:D!sG6fO2S:EQ7gO3S:F!sG6iO2S:GQ7jO3S:H!sG52jO2S:I!zM$w!wK$O1!vS%J!sS5!$~U%!%&a%:KO2S:LQ2!x:$MQ6|O2S:NO2S:OO2S:PO2S:QO2S:RO2S:!w|$TO2S:UO2S:!wm$WO2p+01FQ:5Q:8Q:Wp+01B!s4$:Q:Vf}!s1$<Q:Ufy!s1$>Q:Tfu!s1$@Q:Sfq!s1$BQ:Rfm!s1$DQ:Qfi!s1$FQ:Pfe!s1$HQ:Ofd!s1$JQ:Np+06!t4%MQ6|p+06AQ1tO4!s$9!u~,:6Q1vQ!#:}'K!#:}VH!#:}B:XQ8oQ99Q9:Q6DO1O2S:!%X`3!{G$Q9qQ:XQ9!&L33:9!sD,!sr+1h!sr%!/?R3:;!sr-!$n~3:=!sr66@!sr%!-Rz3:?!sT-n!tK-!,Mo$:\!#W'$:!%TJ3:A!t562x!s\%!/=w3:C!sT,:!$A}3:E!sr-pQ1ZQ98O1S:_O1S:!$>u3:G!uu-:!%-[$:!%P93!|1%!sz/1ZQ!sx%bO1S:cO1S:!$<C3:L!uL0:]Q:aO2S:!%Ku&6|!#a@+!s$1S:feQ:feg03=\S:gQ:X!z1%32Q7N!#HN$>dS:hO2S:iQ!%7B$:hQ5|Q:YO4Q32Q!s=/7UQ99!s=56xQ:Z!sT6YQ9;!s=54MQ:[!sT6^Q:]!s=6aQ:^!s=6KQ:\!s=51kQ:`!sT6hQ:a!sT6sQ:d!s=6xQ:eO4Q33Q:i!|n,!s$3S:jO3S:keQ:kQ:5Q24Q3mQ27p!,Lg6!s%~!s%K6v!#QMC:l!sIC!s$CS:mO1S:nO2S:oO2S:pQ24Q!#A''1SO2S:qQ27Q1SQ!sM%rO2S:s!sM&4L!v`$!#5H%7^O2S:tO2S:!/T@0!#5[$I!~6%v!su$!s8'Q1LQ:lO1S:wO2S:xO2S:y!#9L%zO2S:{O2Q:5Q3mQ:o!#E%%9KQ!#]~1^!#]~6!#abr9I!#TNG!$4n+S:|!#U0H!$5P$!#P'$!w+%}!#O~&:~!#U+B!#ao%;!#TT'4f1!#T,%!/S@%;1!$5J$:n!$5H0!#aj%;2f0Q3m!vj:O4Q:5Q:sQ:{!s/$qQ:r!#eb~!#eb99`!$9@09IO7S;3!v~I!#JN$!#ZT%!#T4&1RO2O3S;4!#Y6'!w-I5!#ew/4Uf0O!-mh$;6!{U'Kf1!t,$S;7!w898f0Q3k!%GI&4b!z}~!z}L!#WQ$!z}/;9!v}I;4Q7CQ!zr+!vgK:!zo1f0!zn+;Q27Q;7!zo<<f0!wB%!v`$O2S;=!vj;!z}&uQ:zQ:5Q4LQ:t!#3M14N!%VK'+04C!wR~!wRR!#b4%M!$,<'!#e]-!#3VJ7^!se,!w_J>!w_4!tR$!$Ap%7^!w[9?f0Q4L!vi>!wQ&yQ6|!s/$vQ:x!wQ2!#8h'KO!1`^$!s5,p+06!wb~!wbP!#VN2VO!#e]+S;@!wmW:w!wmTA!wm07f0!vP$S;B!wp':w!wp9C!|M%!#=/'K!$8u$!w0>O4!#MA,!#=q-g03?lS;D!#M3%L!#M3VI!#M3B;EQ98O2S;F!#Yz$;F!~x$!#g}%!#?K&;DQ;EQ:_O2S;G!sO&G!sO>bO2S;H!sO&H!|6%!sO8cO2S;I!sO&I!wp%2!#I<,S;JeQ;Jeg03A0S;KQ;E!#I#%72Q2QO2S;LQ7Q!%\?%98Q:nO4S;MQ32Q!s@/:_!s@&N!s@4bQ7^O4S;O!s@4cQ:wO4S;PQ33Q;LO1S;Q!#Fq';RO2S;SeQ;S!|:%eQ6|eS;Tg03B9S;U!w}&M!w}WJ!w}BQ;!uq$VeQ;VQ:5g03CBS;W!#[=%L!tI&N!tIWK!yHDXQ7Qg03DJS;YQ30g03EPS;ZQ!$%?%LQ11Q!1o\%;[O3S;\Q36O4S;]O4S;^Q24Q!ty-!su$Q!sp$Q;Z!$%5%5yO3S;_!s^&`O4S;a!y+$Q:5!|m'JQ1cQ6>!,v/$;b!#wu$;!yg$d!#o^$Q;bQ;[O2!$@Z$;eg03FVQ43O1S;f!sm&44O2S;gg03G;S;hQ!1sL&;i!t6'|!#pU$26!s?&j!s4'}!#pO0S;kg03GlS;lQ1k!#TE$;m!#c^%1kO2S;n!sa'l!#cw'!sz%o!so1p!sN'!s\$qQ6|g03HTS;r!t$%f1O3pB0000i2B2HapB012BS;sQ!sS$Q;j!#4I,BS;tg03I8S;up!%o~';vQ!/yh$26!s7$!s1&6rO2S;w!t]1xQ!uI%3iO2S;yQ!u>+3i!u>+3j!v+3z!t['!u'$3i!u',!t}'{!sH&!ss&!sh/!sF$|!tF&6zO2S;}Q;nQ8JQ9|!t61~!t606z!t64<0!t606{O2S<!/~|-BS<2!t9&4QO2S<3!uY,4Q!uY+4R!uY2<4!tI04Q!tI55!tI0!sh0!sF$6!tF&2;O2S<7!tF,!$XT$!tF$2<!tF38!tF02;!tF59!tF0!sh0!sF$:Q;h!|K+<;!v9'>O2S<<Q!{J+;b!tI3=Q;hQ1i!s_&>!yX'iO2S<?!s_,1n!s_3@Q;u!$Em+Z!$K$&<A!$N`$!s]%<AO2S<BQ<1!t`'!$L2,\!$O9-!t,1Q;u!sK&[!sK'!up&!s;'!s8+!tD%C!t-,!sI%]!t_+D!t%3l!$\X'<E!wg,64!wg+!s^%F!uf1G!zU14!wj5H!sH&<C!wb1I!tA'xO2S<J!tA-x!tA+6y!v~3K!t>1x!t>5L!{m1y!y&3M!zJ'8O2S<N!zJ-8!zJ,9!tF3O!zJ18!tF5P!zJ19!tF3QQ;hQ!--x&<R!sN&5~O2!yf,60!tF3S!$4D/!#E{5!$3z$!s+/!$4>&3!$48%3O2S<TO4f3!$4:+!$4k33!si'S!sM/O4O4!#G&C}!#T9T!#ST%!$$b$!$/&$eO2S<UQ9kO3S<V!#TR&!$2QB!t3E!#H4/!22S&O3S<W!t239GO8S<XO8S<Y!$3rY9bQ9[O7S<Z!$4[w!uG$<U!#JE&<[Q9c!#JHJ!w906Q9ZO3S<!$6]&S<]O8!$1tD!s+$?i2C4__x!$#J$C!#Ji$!s+$@!zj3!#5{%Jf!#zD%!{P,f2O2S<^!{L'_!#43%24Q9hf4O2S<`!#Gk'f4O2f6O2S<a!sx,3!$2I%!|</!|~-!$1X-C!#K{$!s+$@f0Q3pQ4Sp!%yV&Q;bf;p+04[p+057O!#Ku$8i2D9__sat590!$-Q$Di2E!s9+!$lF$Ei2F!s9+!#L\$Fi2G!s9+!%|>$Gi2H!s9+!vt%Hi2I!s9+!w%%Ii2J!s9+!$2x$Ji2K!s9+!tf%Ki2L!s9+9!s9$Li2M!s9'1!$#5$Mi2N!s9+!u4%Ni2O!s9+!u4%Oi2P!s9+!u4%Pi2Q!s9+!u4%Qi2R!s9+!u4%Ri2S!s9+!u4%Si2T!s9+!u4%Ti2U!s9+!u4%Ui2V!s9+!u4%Vi2W!s9'2!u4%Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[4cstr!s4$[g03IiS<b!#>?+cQ!0A[$2QQ1m!$Qf$<dO1S<!s<'6>Q1JQ2HQ1mQ;bO2Q6q!sd,f!$Rs+S<gg03JJS<!#?E,iQ;o!#O`+<f!#9D$<f!sE$!zh'S<jg03K1S<k!s`,lQ27!t`&2S<m!sk$!s7$!sk%5Q<f!$R;%!sk'ng03KXS<o!sk,pQ<d!u=&;b!uS$!sS'qg03L>S<r!sS,s!sS,<fQ6>!sS,t!sd$!s=$2QQ<!$`n&R!#?W'!vJ'89!v`&uO1S<v!s<&!sT%SO1!vg&89Q1c!s<-!$lg%!#?w'!s:'S<w!v},Q<h!sE2Q<F!vy,!sc+T!sc+!#>q%<x!t/&!sn'k!sP2Q27!u/&2S<!0A9$!s7$!sy+U!sy+z!wA&z!wA0Q<o!sP2Q<u!yj'!u_'V!t<+!wL+Q<r!sC3!s^+!tK+W!tK+{!s8,!sh+!t,+!sM'!sb0X!s;-<bf0!#Iw%|!ww,6{!ww&}O!$Z[%f!wl'6{Q1cf1!#EI%Q6q!s2+!y/,~Q<h!s=&S=0Q9|!wW/f!#F,$S=!&:f%=1!#F=/S=2Q<k!sK+3Q27!t]&!#X}$!s4$6qf3!sG&4!wB%=4!{]1=5Q<o!sK+6Q<}!w@+f4!#H/%!{^,=7Q<r!s>&S=8!sT,6qf5!s<$f5!sS,9Q1c!s=&S=:!sM&!#M]%=;!vt%!#Pf+=<!#3Q,x!vv%==O1S=>!s<%!sQ%!#3R$xQ1c!sa-?O2Q6r!vy-=@Q<h!sG-A!#S;&!s4$BQ24Q;w!vC$r!s:$!v-,CQ<k!s_-DQ27!t]&2S=E!#3N&x!t=$Q25Q!&Cm$!sg-FQ<o!sg-GQ==!uL&=?!vj0HQ<r!sO-I!sO,6!s>$!sP,J!sa$Q!t:$Qf5Q74g03LdS=Kg03MJS=L!uR'O2Q=BeS=MO1S=NQ24Q9L!#bd$!sD%S=O!$mg$=KQ!s\%!z^&9|eO1S=P!#>a+8O2S=QQ27f8!sK&S=RfE!sc0!#4%%<FeS=SO1S=T!sf,@!zu$f@!sK&S=UfM!sc0!#7j$Q;oeS=VO1S=W!sc,HO2S=XQ27fH!sN&S=Y!$VU-Q!#AH+!#I:$2Q77g03MkS=Zg03NWS=[!$&z$O@S=\!yl$_O2S=]Q!s?$Q!s:&^O2S=^Q!sS+iS=_!s1%PR!s-%Q3!&Au&=`!s\']O2S=aO3S=b!s9'\O2S=c!#^6$g03QQS=d!s}+R=S=e!s1&fS=f!{K%O2S=g!sf'[O2S=hO3S=i!tp'_!s+$!tC+`O2S=jO3S=k!sH'b!s/'cQ!t-$Q!sv,!&G&&S=lO3S=mO3O3S=n!tm&SOS=o!wF$!#Ll%O3!#LnE5Q9SO4f5!sI7{!zZ$O2S=pf5!#M,,!s2-S=q!s5/!#MJ,!t;9<T!sf1!tG+!t^-!s62!tU%4O2S=rO4O4S=s!#N0\g03T;S=t!#JvU!#zk$!xP$uQ!$Hw-O6S=v!#J~H<UQ9w!#J~$g03T_S=w!xQ$u!#OG%6;O2S=xO3!s6&2AO2S=y!$V:,!#MI|!#Pq%VO2S=z!#La&={!$Xe:!um$|O7S=}!tbD!s=9!wLW<W!wA4~!wAJV!wA+Q!w<%<WQ86O3S>0Q=z!w%O!t5?=y!to0S>1!#S+Z!w=98O6S>2!tRA!u[%<U!$c,$>3!$#V/S>4!#RlJ!$X]1;[O2O3!#V,0<O3S>5!t%+6!#S#$!#S'J!#R{$i2\4__x4!s4$\i2]4__x5!s4$]!#S??!s%$==g03UBS>!/Uo%S>8!#C>%2!#?A'f5O2f3!#Ga-aQ<dQ!sY,9!#@4&Jf4Q6=O!sa+mf3O2S>:f6!sd-!t,%5!#@_$>;Q24f:Q!$^\$5!$^\$!$&?$!s:+!#n7'!sg%!s+>!#TC6\!s+$]!#TO2mQ27fKQ1mO2f7fKf6p,1SfLf<f2fQp+023p+05@O<!w>$!#yW%i2^2H!#PP$^i2_2H!wb%_i2`3H!#Rw%`i2a3H!#Q}%ai2b2r!#P\$bi2c2q!s2%ci2d3H!#Qi%di2e3H!#R1%ei2f3H!#RQ%f!sk'g3H!#S2%gi2h2r!#Qi$hi2i2q!s2%ii2j3H!#Sj%ji2k3H!#T2%ki2l3H!#TR%l!tr'm2H!#R|$mi2n2r!u2%ni2o2q!s2%oi2p2H!tp%pi2q2H!to%qi2r2H!tn%!#Rd$_i2s2H!tm%s!s+$0i2t1q!s1$ti2u2H!te%ui2v2H!td%vi2w2H!tc%w!s+$^i2x1H!s1$xO!$<E-JQ9qQ;XQ9<O2S><!$eW'5Q1JQ><!y6,O2eg03U_S>=Q;XQ;\O2eQ30p-0g03VdS>>!#ut&]O3S>?g03WAS>@!#v@,g03XES>A!sO0BO4Q!sy%>B!%'i/101eQ;^eQ:5Q;aQ!$+`$<<Q25Q5z!#M}$>C!$+-a!$ve,!#_cFl!$&}O!td&!$vp&Q1Jf1!#_-%!|c4>!$?r/`O!$-cn!$?%J!#6R15y!#6R&!#6D'!$,mI>D!tz&;1!#3n%1!st$!#3n0!$,d+>E!$>|/!ut2!zm9!xm$F!#bu&!zm&F!t5,O2e!ym&;_!zh+Q!zc,`O3Q!z[0Q!zV,`O3S>G!zV,G!zV6ae!$/5%g03XbS>H!sq/!$+%$!st$O2S>IQ;]Q32Q>IQ;`Q33Q>IO1S>JO3O3S>KO4S>LeQ>LQ8cQ7NQ7NQ:hQ2QO2S>MQ72O2S>NQ>!s?$!s7$p-0f0!sM+p-0f1g03YkS>O!%9[%7QQ1=Q72!$ad+!$&I$T!$&IVQ!$&IAf1O2f0O2O1f2O4O2i2y1yi2z1si2{1kn200112y00012112z12{i2|1ai2}1n!sD&|!sD'y12}!y]$|S>PQ7Q!uh%Q7Q!uc%!$'D$O4!$l++S>!uE$>N!sS79Q6=O4Q1^O4S>R!wA$NO1S>SO3S>Tg03[0S>U!vS&1J!#U>'mO2S>V!$'2$>W!s@$KQ1cQ1KQ3oQ!&iY+>X!sR&YQ>VO2!s@/ZQ;c!%/U'4!$n,+1S>[g03\;S>\!%Ac%>[O2S>]!$ktgDQ84Q7D!#p&&!%DB=!&i-,!u&%!%&81>^!#Y$'!uY$_Q!#e=&!#Xj-m!uo%!&t:&!sP$`!#Xj,>a!#Xj'!sB$b!#e;/>`!#\]$>`!#e;0>c!#Xg'!s\$dQ!#e+-!s\%5Q>`!#X\0>e!#X\'!s\$f!#dS+>V!#X\->g!#X\'!sO$h!sO-`!#X\/>i!sa$Q!t:$QQ<cQ<gQ<iQ<jQ<lQ<nQ<pQ<qQ<sQ!#eO4!y3+j!vX+!s:$!vW+Y!#dw$!sN+k!vV/lQ<h!sA,m!vU1k!vU&k!vU2nQ<k!s[,o!vT1k!vT&k!vT2pQ<o!s[,q!v&-Y!vS0rQ<r!sN,!#hP,>kQ>X!sN,t!s_$!s=$!#hP-a!#df'!#h:0b!#h:7b!#dy&>u!#h=-!s=,v!#h=6b!#h=?c!sc+w!v^&w!#8z%!sn'k!sP2Q!#h27d!sn+!$3X%>x!#h29d!#h2<e!#h2>e!#h2<f!s^+!s5'!#Is+c!sJ4!s_-g!u++y!w^$|Q<~Q=0Q=2Q=3Q=5Q=6Q=7Q=8Q=9Q!#dp$!#df$=<Q=@Q=AQ=CQ=DQ=FQ=GQ=HQ=IQ!#ac0Q=NQ=OQ=PQ=RQ=TQ=UQ=WQ=YfUQ=VO1S>z!#_Z+PO2S>{Q27fP!{&&S>|f]!sO&}!sO,X!#`h$X!sL+~!#`$>!#`43Q=Z!#]w87JO2S?0O3!sE'!#`9'^!sQ-l!#;8'!#_F&Q!#^p+!sn$8qO2S?1!sc-n!sX'!#^1%!tU1?0!sQ'j!tg4^O3S?2!tD+!tB7!sR'?1O3S?3!s{4!#_u$bO2S?4!t-4cO3S?5Q!#`,$!tt2!#`#&!#`%9!#^3&2!#_t;7O2S?6f9!#_$,!s21!sY59O2S?7!sM04!$-;0!#`B7!si/6O2S?8!tD>!s2,3!sk<8O2S?9!s_2=p!sf1!$/r]!#_jJ!#]~$3zO2S?:!#[Z2!#_p'2wO2O3S?;!s6&5`O2S?<!#_pd!#Zv9;O6S?=!u0G5^O2S?>Q7CQ!$0m'S??!$1~E!vV:!#_#I!$_}$!vK%?:Q9PO3Q7DO3S?@!#_@6!#b+$!$2j%2S?AO3S?BQ?>!#cS~!#cS'=x!v8+C!#`?Ax!vh0!ve~!ve&!v_+kO3S?D!vZ=2!vZ+EO3S?FQ=x!#g/~!#g/21Q19!tM%G!vj+H!z};<O6S?I!v[~!v[%!}g/>0Q?G!#f5j?<!#f50?!#WZ,!vgV<\!$8V+?E!$8V$?K!#JN'!y6FK!|j$!sl,<\!s/&!}=%?AQ86!}7&!uz,7S?L!#eX+!#e^R!#eV$!#eN$i2~4__x6!s4$~i304__x!sZ$30i314__x8!s4$1i324__x9!s4$2!#f-D!s%/!#f%'4!#f%+9O2f5!#EM,!#e3$7f8!#@&%Q!#f'+KQ1Jf!%Q#$!#Mw+!#f8+5O2f:!sp0!#@|%9O2S?MQ27f9!s{5Jf8!#g$16O2S?Nf;!sq7:O2f?!sf-f:!s^,7O2S?Of<!#g`3;!#g`$?!#}1&!tB$22O2S?!tO$9!s3&R!#Yk'?R!uW1!sN$Q1Kf:f8!us/O!$=E<!#hF`~pB113!sP$31!s+$2!#h^127f[!vl$!v8&MO2f9fMfTf[f8p,1SfNfUf\f>f4fSf3fZf2fap+02DOC!#\x-!s+$^!s+$_!s+$`!s+$ai333H!$:[$33i343H!{6%34i352r4!s2$5i362q!s2%6i373H!s}%37i383H27!s3$8i393H!{o%39!sk':3H2!s`%:i3;2r3!s2$;i3<2q!s2%<i3=3H!$;N$3=i3>3H!$;n$3>i3?3H!$<6$3?!tr'@3H!$<o$3@pB212b!s+$c!s+$d!s+$e!s+$!#jC%!s+$g!s+$!'@|$i!s+$j!s+$k!s+$!#is%!s+$m!s+$n!s+$o!s+$!&-q$!#i+$!#iO%!s+$!#iI%!s+$!'Ak$u!s+$v!s+$!#i2%!s+$xO:Q!#]vCO!#]vVL!$aAB?S!%Io8O2S?TeQ!s&'8cQ>NQ>PQ>RQ>SQ!#\F&!tU%n!%HG%9xg03]WS?U!#[C%9xO2!#[@m!%ZQ$JO2S?V!#[KM2J!#[F2!tb&2!%QFV!%PXC!#8}$lQ?V!#9?%!%PcQ9o!#4+%9n!u1$!%PWCO:S?W!yV??S!%G43O2S?XeQ!s&'9}!xM%!%FC$g03_2S?Y!sw&?S!#bc%>QQ>TO3S?ZO3S?[eQ?[Q74Q78!#bX$?\Q?Z!&&/$?\g03`8S?]Q1Ig03a?S?^Q8{Q7GQ32Q30Q36!s/&7GQ33Q30!z_%S?_Q32Q1?Q:hO1Q8OQ:h!%P-,?`!sD/?`Q33!s4'O1S?a!si%bg03bRS?cQ2\Q:jQ;RQ42!|ITM!|I5O2Q>KO5O7Q!uy%ddQ?dg03c^S?ep,2fxQ1IQ!u`%?_Q?b!tL&>Kp+06!tNRN!tN5S?fQ8h!}r%Q2!1YT%6OQ2^g03diS?gQ9:Q8UO1S?!ss$:hQ8p!2Xm%!s4+!#f'&!s9&:`!sB-]O1S?i!s7-^O1S?j!sQ'[!s/']!s/'Y!s/'e!s/'\!s/&9:!#;g'!tL-8r!tG,d!s=-t!sK0uO1S?k!so'9!sW'Z!s8';!sR-y!sw,^!s=-{!sw0|!s40}!sY,a!s=,90!sK/9!u,092!s403!s404!s405!s406!s407O!xB$!zn$3!s$;S?l!sC=!s$/S?mQ33g03f2S?n!#7d$:cO1S?oQ!$u_$!$vD'!$v3'!$uz';PQ!$v'11[!%=?%:m!|]%p!%>L$!sJ0!#lc%!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=87J!s=88q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=890!s=9!y>992!s=93!s=94!s=95!s=96!s=97!s=%!$~;+!s$[S?q!s1'!t3$YQ;\!s/'_Q33Q;Y!#bH%33!#{o%;YO2O1S?r!sE'Q!#|2$>NQ:hO2S?sQ7Q!s4%Q>R!%}b+Q32Q!sB0Q!sB/3Q?sO1O3S?tO3O9S?uQ:3!#>A&4Q7Ng03g8S?vQ78!%[l$2S?wQ7QQ!s9,Q!s[$O4S?x!#=N%wg03hAS?y!#:g+7G!#:j%!#<>4?f!#;X%S?zQ!%\{&8Q?xO3dQ7Hg03iBS?{Q16f0O1Q16f!&@X%1pQ16f2O1f1f0!&:\+3i`S?|f3f2O2Q!s/$!%h/$?}!#O/-Q?|!1,;$!s/%0O2!&r[%6f3O1!sA$!#qf&?~Q?}!sB&4O1!t$$!sB&g03jJ!3zm%3f0n20!$%=&12!s-%0i3A2b2pB013Ai3B2b1!s2$BpB012}S@0Q!uR4?!#Np$A!s+$BpB1!sO$1f0Q1<Q2]Q1vQ2\O1S@2!#GI%2\!w@%!uM$!sK%!uO$Q1<Q@2O2O3d!'bY%xS@3f6f5f4f3f2Q8IQ?\Q?Z!s+$!#C1&!#JH$R!#JHVOO!#JHA@4f0O3i3C1l!u}$Cf1Q?]!y>7zO7f0O6ON!&>#-g03jnS@5Q@4g03l3S@6Q?uO1S@7!xq$24Q2~Q1pQ30Q!3dc$3m7S@8g03n?Q:jg03oGO2S@9Q@7!#lE$6O3S@:!xM$!&7H,T!&7H4!tM$40JS@;!$-I%PQ@4Q?uO!&?f;R!#B;%P!&Mq2!%Vz$@4g041NS@<!u;&=O2O1g042PS@>Q@4!sb$g043WS@?!sJ&@O!'_%&!#V/&!&8~$!&AF/@5!x4&S!x4WP!x4DAQ!w70!v^5U!v^8Q!vY+QQ@A!vY@!+IN%6Q!vY:AQ!vL%Q@>Q@A!sy&!v:9!&DXF!1Bg%6!1Bg38V!s=,!&BC4Q!&=+&@B!&BC2@B!&BC?Q!&B>'!'&6%2S@C!$7$%!&B>4!1Bl$!&B>QR!&B>'RO!&B>D@CQ8]Q!&@c]!1CjF!z\2U!z\WR!z\DD!z\CW!z\BSQ@D!z\@!'/p%6S!z\:D!z\/D!sy&!z\3!v%0V!v%WS!v%DEQ@7f1!v%51q!#;^$S@F!v2&X!s5%G!v5>TQ@E!v5@V!v5&T!&N-$@H!v8+1!v8'E!v8/E!s|&!v81!}fG!1Iq%6!1IS$S@I!}i4!1Im96!1Im'@!0DO+S@K!}l'JO1S@L!}oHV!}o+M!}o<!0@=&@N!}rQV!}r+V!}r,S@O!}u=M!}ub!1K'5S@P!}x4!zo+X!zoWU!zoBQ@7f3!zl8!&AF$@Q!t|&[!s5%R!zl>W!tw&Y!twWV!|hDS!{p@Y!z^&!3Ty$S@!&Vx+4!{p'S!{p/S!sS%!{p4!u~47!uo%U!u~&\!s5%V!u~>X!u~&Z!u~WW!u~DW!u~@!':c%6!':E$S@X!u~+5!u~'W!u~/W!sS%!u~0!~nG!#]]&!27m$S@Y!~n4!28/96!28/'@!/&Z+S@[!~n'ZO1S@\!~nHZ!~n+]!~n<Z!~n'^!~nQZ!~n+Z!~n/_!~n=]!~nb^!yp%`!~q3a!~q4!z`29!s_%bQ!sb3!zT0[!zT&]!zTWZ!zTDc!zT@!1Q,%6!1Pg$S@d!yD+8!zT'c!zT/c!sS%!zT2!uD-\!uD&^!uDW[!uDDe!uD@!'@y%6!'@[$S@f!uD+!&#T&@e!uD/e!sS%!uD-!|pG!2>G%6!2>%$S@g!|p4!2>C96!2>C'@!+|[+S@i!|p'hO1S@j!|pH^!|p+k!|p<^!|p'l!|pQ^!|p+^!|p/m!|p=k!|pbb!|7%n!|p3o!#<c4!y~'^!y~&`!y~W]!#<kB!y{?!1Lm%6!1LO$S@p!xm+<!y{&!th%a!thW^!{hDq!{#/!v\$_!{#1!u+9!'FF%6!'F$$S@r!u++=!xn$UO1S@s!sH,O4S@tf!%K8$2!s{0!sa3!ug+b!ugW_!ugDuQ?h!ug+u!tp%33Q?!28+%!ul@!+Z&%6!+Z&1>Q!ua%!+Y{&!z4%ef0O1Q@tQ@0Q!#\R&8VQ@s!&so&U!#\J18V!#\J+s!#\J/!#8R&r!sM$UQ!4S_%<!sj$dO3Q@sO3Q8I!|L$s!|[$!u79!1Fg%6!1FI$S@v!u:+@f0!s?,O4i3D1bpB013Df1Q8Vf0O6!s{;!2HZ%6!2H<$S@w!s{+?!#4o%!2HV&g044ZS@x!#5jC!'I_%6!'IA$S@y!#5j3!'I[96!'I['@!'>i3@z!#V7Id!#5d'{!#5d;d!#V7Vd!#5a'd!#V7F{!#5^a!'JeAf@Q:5!}B1!x~-!w-&!1Lc96!1Lc'@|!#@0+AQ2aO2S@}Q2cO3S@~!#:2%A!wI+|O1SA!#h3'=Q@}!&EM-A!'_G/fAQ2gO2SA3!wj6!xV&2SA4!wj<c!wjE!t4%jO2SA5!wt3c!wt+c!wt1!sa/nO2SA6Q1!4Lm'A7!sI3pO2SA8!xC&A4!xC:!sX/uO2SA9Q2|O3SA:!x[,SA;!vp'<!xa19!xa&!1OH5SA=O2SA>O2f0Q:5QA0QA>Q@|g0454SA?!wM+!#6y+f!#6yVc!#6yAg045RSA@Q?m!y=$O2O1Q2cf=Q2aO1SAAQ74!{f$cO2SABO6Q@~!#5&%2c!v:$pQ1=f0!yr$!#4I$QABQ1qfB!z5%ACf0O6i3E1ApB213Ei3F2_H!sQ$F!up$<QA=QA1g046VSADQA;Q;fQ;gQ;iQ;kQ;mQ;pQ;sQ;tQ;vQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<2Q<3Q<4Q<5Q<6Q<7Q<8Q<9Q<:Q<>Q!%dv071!$]R&A!'1N$!$`h%AEO2!%ds773!$^@&6!%ds<72!$^e'!sf$!s;+O2Q!%dh374!sS&!ss2<EQ<GQ<HQ<IQ<JQ<KQ<LQ<MQ<NQ<OQ<PQ<QQ<RQ!%`V&!$EL+!%`V9Tf2Q7|O4SAF!$VkB!%3kV?A!$Jk0AGO6SAH!$KgBAG!$O:v9^Q!&5j+!$O@$yO2Q9`!$JU'Q9WO7SAI!$P`|?A!v%+JQ9[!%aE-cO8O8SAK!$KqO!$K#&B012A!xb3!$H2$0!#8A$AL!%1\+AM!sB&!#8]%ANQ24Q!&h}'3!&h}%f!#O?%!$FE$3O2SAOf6O2f8!zR/SAP!s5/pB!&i$>f0Q>!&uu$?p+07;O!&/[%4!%^\%!s=+fHffp+052!}F%9!$<L,D!s+$E!s+$F!s+$G!s+$!%,F$!vT%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$[O2i3G2HcpB013G!#7~$f:f1g0475SAQf1Q3!4\C'4O3Q35Q7Hf0O5O2i3H2Hr!s`$H!x$$0!&-#&i3I3HmspB213!u?%xi3J4__rc!s:$J!s[$Ii3K4Hinv!s4$Kf1f0O2n211100001012!#:E%!t'$xi3L3Hf!t>%L!sSEM2HR!sR$M!sRC!s+$1!sL'0!sL-122000i3N1e!u-$Ni3O5Hacc!uQ%Oi3P4Hac!uK%Pi3Q4Hsok!s4$Qi3R3Hfb!s3$Ri3S3Hv!s3%Si3T5Hpin!sk%Ti3U4Hsc!$K1$Ui3V4Hsc!$M,$Vi3W5C590!s5%W!#U%;!':c/!#As$!'8Q'!'3F-ei3X2Hz!v6$Xf0O1Q2eQ8aO1g048@!'3D,!%/b-!#6u>!$H='O4!#6wv86!%Cd1!#6qC!#5KZ9GQ;@O7SAR!$[n_!&i&%!',P'AS!uWD7CQ!&iG'SAT!&x^$!#6:O!wm+AMQ!%lz$!'~m%<^Q27f2Q!4ww,7!#5Z'UQ27!%[\%O!$V`8!#5W1f0!#5606GO1f2p+04>p+06=O!tp%!$JZ&!%c{,6qQ88Q6z!yw,!%36%Q26O3!z<$9T!#Fn%!'@1%2g04:6SAV!u%$!s@0!#?_-6F!sr%Z!sJ2O3Q8[Q30Q!sg/H!sg7HO1!#h\HN!#O~%L!#T/00Q8X!s=,O4SAW!#Kv2K!#Kv&A!09L+SAY!#K^%AXO1SAZQ!#P+<f3!#K,;!12E&A[!#OtPL!#J~'L!#^W,A!#j2$!#Ow5f3!#OvaP!#J;6]O!#^S01!wr,!2MY%2!&pD&!&o&&K!#JE%!&;@\2Q!$}v-J!#GJ'^!sA&26!s/'?p!&;t2SA_!#J~&!#Z}4A`O3SAaQ!'<J&Q!'<$7!&bm'?oO1SAbO1SAcO1SAdO4SAe!sa'>Q36Q9AQAd!'<1,Af!sw,8nQ:^!&8W$Ag!'={8Ah!tW92xQ1bQ8p!tQ&iO4SAjQ!'=\/4:ZSAkg04;LQ64QAiO2SAl!t&/mQ!'=d+AnO3SAoO3SApO3SAqO3SArO3SAsO3SAtQ!'=s'K!wq%!'=s&\!&Je1!%Bk+_O!%?u/SAuQ!'9'&Q9eQ!'+`&!'+T4;!&L/$!'+T/SAvQ9pO:SAw!&x5>LQ!$^W1!&@r\!y{1K!y{+x!y{9!&AN/SAy!y{>z!'&,NAz!'&,/A{O!&zB6KQA`!'&,/AaQ9?QAs!'&,/A`!$X},A|QA|O3!sk4?O4eSA}!sn,AeQArQ!'&$'K!'sY/JO1!s0,fH!'&6&!sB,Q!#6F2!'&D32!$_P@!#?CD!'oJ,!#<_>SA~!t]+f0!tU%112:SB0f0!tn&LO1!$^~0!xp$!uD+9yO2Q9z!s80!u<I!#@z9!#@9C9GQ!#?7$!$aUHLQ!&Q9$4Q9N!&Q?$!#>[1!'p{%!uc'p+06BO2!#>4/3O6O8SB1!|vJAz!%Js$B!'&05!{36AdO2O3!{'=Ae!{'0AfQAqf5!#?o+!{,%AdO2!z}$O1!sg4f!sg1hQAp!#4l52y!#4l$!#4D$Av!$fu^!zbC!'9=42xO2SB3O3SB!&d2&SB5!soAB4!'9=`!tB%6O2SB7Q27QB6!$gdFB8!xvMAg!#5,;!#4f>Ah!#4f3oQ!#40/jQAnf9!tWGB2!u^$O1Q1b!zD?i!zDBj!y[1!#;q'!%<2;!%:L%d!%;\3aQ=hO3!%9#%Q!%q~@<T!%7n-SB9!'MB;=r!sP1:O4O4SB;!%6gC!#^cA7C!'7B,!#NFA!#OuW!#^,$7O2SB<!%lf2B=!%+__!#8\$!#]o+B>!suC!'I5-!#_GrB<!tV+?Q=|O7SB@!%/xH!&bz%!v7+!%+f`!%+$=7!#_]$!#y>%f3Q26O3!#`'+BA!s?&2f3O3SBBQ!#`&-6!'J%&BCf!x=$DQ!#`0'6O2SBEf9O2SBFQ27!%jw$!%%;D!%%%<!%$c-!#:]+!&eL$BG!#R41!#M1/!'~62L!#CP&BHO2f2f7fDp+04C!#;Q$;SBI!#>>/27!#9i&l!#9i$!#324mO4eQ!'=A$Aa!'=A+!s$'!';v+!sU$!'<O'AtO3O4SBJeQBJQ!'=?1LQAz!'=?'Am!s/'j!#J,2!#J?'!#Jw'AeQ!'=E$!s$%SBKO3SBL!'=P0LQAzQBLO4SBMeQBMQ!'=K1O!'=K$BN!'=K7O!'=K$BO!#v|-BP!sM6WO2SBQ!'=K$BR!sG6ZO2SBS!'=K$BT!sG6\O2SBU!'=K$BV!sG6_O2SBW!'=K$BX!sG6bO2SBY!'=K$BZ!sG6dO2SB[!'=K$B\!sG6fO2SB]!'=K$B^!sG6iO2SB_!'=K$B`!sG52jO2SBaQ!'=K'!#UK$3SBb!sS5:KO2SBc!'==$Bd!'&o$BeO2SB!tW$gO2SBhO2SB!tE$!t%$kO2SBlO2SBmO2SBn!'==$JQ:5QBPQBn!'=K'BRQBm!'=K'BTQBl!'=K$BVQBk!'=K$BXQBj!'=K$BZQBi!'=K$B\QBh!'=K$B^QBg!'=K$B`QBffh!s1$bQBep+06!t7%d!'=@%E!'=@=SB!#WO,BN!#y</!%-Q\!s6$BH!#Nf8!%-s/SBp!#Nf<BqQ!'=^4!{Z$Q9qQBq!'=^5BQ!sD,!'=N4BS!sb-!'=N3BU!sb-!'=>3BW!sD-!'<{3BY!sD-!'<k3B[!sD-!'<k3B]!sD-!'<[3B_!sD-!'<S3!{9%!sD&!'<;3Bc!sD-!'<0EBreQBreQ:gQB!{r'!|`$seQBsQ:5Q!'5:$!'4q$!'4V7MO1O2SBtQ!&zl'MO!&w3$SBuO2SB!3ap0!#8c'M!#8c'!sQ$xQ27QBwQ?pO2SByO2SBz!s_0!yb%!t<&{!#:2+!t<,!}k$}!}s&~O2SC0O2SC1O2SC2!'5nF!',o7Q;0Q!'2R1!'&S3SC3!vJ$sQC!t5$!'2U,Q;5Q!'/#2f!t69:Q;<f0Q!''d,f!t75!''g&C1Q!''gGG!t:9>Q!'$P5G!t=55Q:5QBvQC0!s/$tQBu!t=2!xe+OO!'$S/O!#RI$!tN:AQ!&}-3OO1!scBO4SC6!tV$zQB~!s/$xQBy!#J?5!#q13U!'%UZGQ9W!#HfD!&_',9G!#}[W!#DZ/4Q9Lf2O2Q<`Q!&\h&!#|P@!'fI%7!|n,O!|n'C7!s-$!#C4$C7fBp+04F!#n60!va~Q!'r2A!#HJ%!&4m+C8!w6P!#INFAQ2QQ?p!',J,!whdf2!&Iu$!$0v$Q<`!#s;$?p!#HB3!wv?!{e$C7!wdBO4SC9!{U$}Q!&,2$B{QB|!}?5!#5h$!}?'SC:!s8,p+06E!}BF!sW+O2!sc@!'/J%SC;!#?B+!#7V/!'/L'P!#?<VM!#?<+w!#?<8!%=f/SC<!#?<<C=!'/w$C!+I^%C>!'/N9C=!'/w$C!+I3%C?!sO>bO2SC!&NJ$QC@!'/w9C=!'/w$C!+EX%CA!'/w&!sO5?oO2SC!'4=$QCB!zn%!sO7A!sx$!+DV%CC!'0q4O2O2SCDeQCDeQ;KQC=Q!%0O$!%96O?oQ?pO4SCE!s@3A!'0U%CFQ;QO3SCG!#Lk,CHO2SCIeQCIQ;TQ!'0D'Q!xuWN!#m,4N!#5-'J!y/9!%BG/SCK!y/<!'1%$CLeQCLQ:5!'/%+P!u%&!%'?\!s6$C7!to9!%'a/SCM!zx>NQ;]O4SCOQ!'0q-PQCNQ!'0q12x!'0q$CP!'0q$CQO4SCR!s^A!#uZ$;[O3SCS!s^&TO4SCU!#A|$CV!#Am$;dQ;e!$Apr;Q<=Q;u!$$s/]O1O2SCW!xP&X!#5x&W!$@v1!sZ/_!$%O'!#6y0SCY!$B}46_!yU+Z!&^o$C[!t3'ZO2SC\!'$x8!%~P&SC]!$+'5SC^!'$~+`!$C156`!$C10>v!$Bzj2!$31>!%sD-!#cT'=rO4SC_!#cS-!#cz34QB9O!%sKE!&ytD!#b?D!#aH[<[Q=|!+0:[B?Q>2O7SC`!sg+!&yP&!#a/cB!$B06!s%&!#Fp$Jf3!&=g&!&yH'!#a0%!#aI0!#8K%!#a7$4!$B;&!&h[%BEf8O!$BE,5O2SCaf:O2SCb!t9,5!&yw>!#aCO!s+$A!#?S-i!#?S'c!&zL2!sG,;bf<fTp+04`p+05<!}?%!&M%-!$BvGSC!%`~$!$By|Zi3!&wc+!%cM$!$C:%!&5fP!#4N-V!#5&$e!#3F%f!&2s+!sL/W!sL%gQ!&2~-Cg!#E6&6q!s3'SCh!$22+SCiQ<h!sA,j!&2l2!t1/X!t1%k!sR&!'@@%Cl!#6:/SCmQ<kQ!sL+n!&2v2!sx/!2/`$Co!sR&!4;5$QCpQ!&6t/CqQ<oQ!sL+r!&3$/!su/Z!su%s!#6=%!&76+CtQ<rQ!s?&SCu!&32/!sh/!&eo$Cv!sh%Cv!sh,w!vn$!s?%SCx!sb6\!sb%y!sI&zQ!&7x-!'9C'C{!&7{2^!&7{7^!$T2'!#9;+!s:'SC|!x1/}!&7{+!sH,~!x8&C\!wk$Z!wk1D!&7g,!#:p'D1!&7j8!#:/&SD2!wg%D2!wg1D3!&7m+!sS,4!&7p5!&:w'!wc-D5!&7s+!#;m'D6!sd,>v!sD&bO!%IA+D7Q>u!sD$!%}F$!&7I~!&7I&fMQ=SO1SD8Q24Q!&om&!vw%SD9Q>zQ>|!#Ri-!#7f6!#<a'!&5B:!&4E$aO2SD:!s:'kQ=a!#Cg%!&5?4!&51+2!#z`,mO3SD;!s['!&miL!s+/?8f7!#=|,!s2/2!&ls$7!#>C5!#>u67Q=r!sU$!t,06!t,;!sQ-!sh,!sx4p!#PG'!&3r~!&l^/!&3g211Q2t!$7O$Q!&lPf!&kp<9O6SD<!+IQy!&,H-:O2SD=!#YD&D>!t_;:O6SD?O7SD@!tbD!wF:!&lcU>0QD=O3SDA!w1L!$%'V=z!$$x2DB!#F%d!&m][?=Q!&l_0!#F%R!&24/!&lO-!#F-_!&lG$~pB0130!#F@4i3Z4__p4!sF$Z!#5iD!&,_'3Q!&,_'7!$aA$!#8F&Q24QCa!#F407O2SDCf!zv$D!&+r/6!&+r14O2f9O!&+728!#GX1!s<%6!$&91DE!s?&!'7r%DFQ24f@Q!&+h$9!+Mm$DG!&mK'4Q?MfBO!&mU&9!&mUM!#H,T!&+M3!#H?0!s>$Z!#HE,7!6N@&SDH!&nB%!&U7%DIQ27fL!#<t%Jf8fSfLf!+'>$!sa+fTf=f3f2fYfcfdp+0!s@$5Lp+06oO!#HZ$!#`v%!s+$!&+w5pB213!&'c%!s+$<!s+$=!s+$>!s+$?!sJ-!&'A~!&'AoSD!2zi%!#MT&Q9qQCN!&mK$DL!&mK0DL!&mK/Q>=QCN!&mF-Q>?!&eQ+PQCNQ!&ls&!s1%!&eC3COeQ:5QCRQCVQ!'dH'2yO2SDMQ!&ls~!&ls5B!'~'P!td&!&ls02xO!$FK1!{E%!#vw/dO3SD!#O&$!#hj0>DQ!&jP1d!#hU0SDO!wu9!{e$P!tM&!wu'P!&jS3CNQCP!&jS5CQ!&jS-!x$%A!sB-SDQ!x6+DQ!x66R!x6%U!#kw%!x6&{O2SDR!t]&2z!'iB,DS!#_Fq;uQ!#L:&DT!tN&Cy!#_-=^!#_-:DU!#_-+C|!#^t$DV!sy'|!$zv1D!$zg6SDW!#^_+_!#^_6_!#^_0C]!#Kd+X!s/%!#^bLQ;hQ!6No%QDM!'\a+2z!#7c1!#:p@!#_;D!#H:16!#G3,!s2/!#_Z$f6!#G$1!s65!#G8&!#_v3!sQ'<T!t#/O!']I~!']I%<UQB3O3SDY!$E92<X!#CAxD=!#CA3Z!#CAd!#G}b5T!,3D+>2!#CQ[9bQ!#I{]<[QD?!#Du_=!x//]!#Dqp!#d,1!#DcG!#8w&3!#7P&!#d<'DEQBAQ24QDCf9!#cu%Cf!,J$%=Qf=!s0%DCf?!#3Q'1Jf7!#crJ!#BwS!#Bq9!#c~&!$&[/i!#XV'[!#5A$!#6j1iO1O2SD\!sC%D[!#dc62zf1fSfTf\!#dg2A!#;H,!%$_MSD]!s/$!#dgwp!#dZ/b!#6~&SD^!&rp+2y!#IA'Q2z!#^X%!sN'_!#^Q,D`Q<!#7i'SDa!&rp/D_!#c?$D_!&rp0DbQ<k!s[,c!&rp/!s[%5QD_!#^91dQ<o!s[,e!&rH+2z!#]{/fQ<r!sN,g!sN,D_Q2y!sN,h!s_$!s=%QQCfQCiQCjQCmQCnQCqQCrQCtQCuQCwQ!#be$!#bH$C{QC}QC~QD0QD1QD3QD4QD5QD6Q!#^i~!#^i:QD8Q!#^PL!$Y@2!&l]4]!&n;+cQ=i!#]m,!#]k+SDi!#<Z==q!#]J&5!#tg=5Q!'Jv$SDj!%%QC}!#6FYD>!#s@$Dk!sgD!tH:!#Y-IDYQ9wQ!#XxM!#X2f!uk;<!#Wha!#:W/!#Wh+SDl!#9tc!#9nR4QAOf5O2SDm!#W6%7O2SDn!#Vz/5Q2x!#Vz$>:!sF%o!#Vv'DEQ>;!#VY,pQ24f<!#IM$f7!'Dk04QDCf>!#VF'7!#VFDSDq!#:DW!#:>8!#Uw$DIQDJfS!6W^$!#U_/!#U]-!#UX&@SD!#SE$!#U[~!#U[~!#U[cs!#Pd7AgO2SDt!#U[1t!#U[6CS!#Pd6TO3SDu!#Pg;!sE$v!#Pg+v!#Pg5U!'<<&O4Q!'<9'!sn$!';}%!'<-&CQ!s/'TQ!'</$O3SDwO4SDxeQDx!&Zc&!';s?!&\vD!%yt\!s6$<z!$5;8!%z>/SD!$}3<f!'<A1!'<26!'<$=DzQ!';\'>RQ!';e:Ag!'<:2D{Q!'<:=2xO4Q1bO4SD|Q>SO3SD}O3SD~O3SE0!&^o'Q>WQ!';E0>[Q>\Q>]Q>^Q>_Q>aQ>bQ>cQ>dQ>eQ>fQ>gQ>hQ!'6k[>jQ>lQ>mQ>nQ>oQ>pQ>qQ>rQ>sQ!'4<4!#F1-e!#Uu'SE1!$$R8!30,$E2!#{U/E!|$'Q6q!s3,!#Ag'E3Q<h!s>'SE4!$$O>g!t-%5!sR&!+~b%E6!#W[/SE7Q<kQ!sL+8!$$O>!+qf$E9!sR&:!~3%E:!#DS0E;Q<oQ!sL+<!#{_/!#I;&!#D[,E=Q<r!s?'SE>!$$=;j!tM%!,fb$QE?!sh,@!vY$!s?%SEA!sb6k!wV-BQ!$$:-l!#KC&EC!$$:2m!$$:7m!$$:5!s:,!tc,D!$$7+!sE'SEE!'978n!sG+!+PU%EF!wm2G!$$Q+!sS,H!$$Q8o!sG+I!wi&I!wi2J!$$Q+!sS,K!$$Q470!$$Q5EL!$$Q'!sF+SEM!sd,AE!sD&1!$$Q,EN!s|,!%ZT'EOQ!$ED,!%Yn'SEPQ!#I2~!#I2;>}Q>~fe!'8{$E!,Ko,!'D}$f!'D|&SER!$%0J2!#Ip4!'9/98tO2SES!#Ir'!'6f'D:Q?5!$%G;!sc&uO2SET!sX,!$&&'!$%M&!$%O'SEU!tX3ES!tB'0!tj3D:O3SEVQ!'rs&!'92>ETO3SEW!tg1sO2SEX!s:1rO2SEY!s:'b!'9/W!#L90;!s<1{Q2Qf:O2f;!#Lm,;!$&Q/!'9g6?9!sW;f4!#bN%!'9/=?6!sd2!t[/;!t[1!t+2!'996?7!su2?8!u;3O4SEZ!$+>~2!'->0!'qq2NO2O3Q!'8q/SE[!#LeY!'0x<=O6SE\O7SE]!#b$Z!t#9>O6SE^!%'XF5XO2SE_!'661SE`!#R4~2QQ!'9_-?BQE_!w10a!v,Z!#fGE?>!#f?&??O7SEb!u_~!u_$!'8d,?FQ?>O3SEc!$3$b?C!xi;?O6SEd!'7d~!'7d6!':mO!%l6WG!%\=Q!%4S]dO2SEe!#n>2Ef!tAC!'9_-!zusEe!tX&SEg!xi;@O6SEh!xi-!'980SEiO!$2Js3!&d,$2i3[5__x1!s;%[i3\!s5$!sD%\!#Z?W!s%4!$2x'5!$2x+;!$Q~$!#Bm+j!#Yc%<O2SEkQ24f>Q27f;!#@p'l!'9l28!'9l5?Nf=!s|/m!#Ai+!-6U$f<!sw+!#[x0:!$3t'?Of>O2SEo!$4e-!sj%=O2SEpfC!'9d-<!$4P+8!':$$!$4P1>!$4P7<!s<8!+:&$!t?,!tW$qfIO!$60&1Jf!'tj$SErQ1Jf=!s3&s!#Wx'Es!v11!sN$Q1Kf>!uy$!':FUSEt!sMG!#]{E!':a93[!s+$\!#^G=!$5R'J!$y_&27fc!';3-U!s:%NQ89O2f:fUf\fcfNf9!#^s,JO1fVf]fdf?f5f4f[f3fbf2fiftfup+02Pp+07@OKSE!#\M$!#_%L4i3]3H3!%mM$]i3^2r!}U$3^i3_2q!s2%_i3`3H!sX&`i3a3H3!':\$ai3b3H3!%nQ$b!sk'c3H2!':\$!%oW$!sl%!~O$3!'<6%!s+$!'</%!s+$:!s+$!#``~!#``~!#``7O:SEv!#]cD!&k'\!s6$!#Qf'P!#O]'!$t+9!&k_/SExO!#]u:SEy!'<@;EzeQ!s&'!#`[$DzQ>RQD~Q!'7h@Ey!$57$E{!'7k1E|eQ!s&'!sx+D{QD}!#]I22{!#]IaD^QD`QDaQDbQDcQDdQDeQDfQDgQ!#vC1!#]ILE1QE3QE4QE7QE8QE;QE<QE=QE>QE@Q!#Y=$!#X{$ECQEDQEEQEGQEHQEJQEKQELQEMQENQ!#Ts$!#Ta~!#TaCQEQQ!#TA^!#Rp+!#R;&!#QT'!'eX'!#Ry'EV!#w:'!#w<3O3SE}!#Qe'!#NZD!#MCD!#LaD!#KJD!#JFD!#IU~@Q2!'[I,B3O3Q9wQ!#IR6!#BW~!#BN$!#BEnEjQEkQElQEmQ!#@k32xO2Q!#@a,!#=i~!#=iFQ!#<OT!s+$]!s+$!sP$3!sP$3!sP$3!sP%b!sJ-!#;x~!#;x~!#;xk~!#9;A!%a47O2SF0eQ!s&'!#9=+|!'OQ6!-FW$41!/lW$F1Q!'OT'F1O2SF!'OWm=u!#UV&!}=:Q!+'q-x!+'l3F3!tZ&2!%gXV!%fjB!#3U$B!tu$!'OOWB!u6%JQB!,16%!%fiEF4!xP<E{!%e,-O2SF5eQ!s&'!'OG$Dz!%XI+!'3;+Ey!#vM&QQE0O3SF6O3SF7eQF7Q74Q?\QF!%\p%?\!'2Q+!%|N$AcO1SF8O1SF9!'OD536Q?_O3O3SF:Q!'Ny1!'OM2AdO2SF;!sMDiO2SF<Q!'OT$!t&%=!':;+CH!'OSVQ!#DA4Q!#DA&F>!#DA8Q!#DA/F?!#DA-O2QDwO5O7Q!vk%@dQF@Q!'P30F9QF:QF=!u+&D!#|W$!u-QR!u-5!+o4&SFA!u-9!''L/SFB!u-/SFC!'Pp5SQ2^Q!'Pk%WO1SFDQ!'LB'!'Pk,9:Q8\!s4+!'Pf'!'P^'!'PVY9!t,,2!'Me'g04<TQ:d!x}$!sG7Q!'PNGoQAgQ:aO2Q!'N32SFE!s71!sA/FQ!&aG%QF8Q!%;qL!%;`'CFQ?qO3SF!%;O,Q!'D}1CP!s/'SQ!'E-,O3Q!'Dx0!'DQ-D|QAi!'Dh4D{!'E+=RQAdO4Q?t!uS'HO9SFIQBL!#3n&4Q!'Dg3!sF$O4SFJ!'Dg&Q!'Db'!~g%!{A%!}M5FC!|&&SFKQ!'Db+FJ!'Db$Q!'@s5F6!'@s5!'1+\!s6$<!#ON9!'1N/SFL!xf/!#ON0FM!&%]&!'AA0!uu/FK!'AA6Q@5QFMQ@6QFIO1SFN!'A77Q@8Q@9QFN!#t9$6O3SFOQ!%ZU$38Q@GO3SF!&L|+!'2P4FMQFI!&hy1!'26,!'5H&FMQ@<!tX&QO!&in%FM!sj%@?!s@&RO!'@JNW!wcWT!wc,!&179T!wc1S!wc>TQ!vu0!vX/!%fC$!0X1%SFU!va<UQFT!va5!&?S,!0[U%6!0[7$SFV!v{5TQ!vs-T!s|&!vk9!&@m;!'5y0Xp!'5y,SFW!u%$K!s+$!'5S9!&bV%FX!sK$!'4768]O!&>c&SFY!#a]-Q!'3O5!x[2!'1\\!s6$!#:W'!+~{&SFZ!xm9!'28/SF[!xm>\!xm=@RO3SF]!xd<WQF\!|G6T!xJ5\!xJ/\!sb&!xJ3!vI0!'2#\!{~%{!v79!'2I/SF^!v7>_QFN!'?<,!v7+@FQ@VO3SF`!v7<XQF_!v76!'2v+!'>h&F_!v7/_!sb&!v71!{S=Y!{S4!'2^&SFa!t_$[!s+$!'28,!{@&_Q!zz3!'/X4!wQ+\!wQWY!zt5Y!zt+b!wc9Y!wc1c!wc<QFN!'<0,!w`,!'<#&!5W0%SFd!wi<!'1Qd!y~%!#Dh9!'1s/SFe!y~>f!y@6!'1b+!'<8&Ff!y@/!u1$[!y@5!v-2!'</&!/Gf%SFg!v-<!'2;d!x[1!,Pi&SFh!v@9!'2o/SFi!v@>j!v@6!'2^+!'<R&Fj!v@/j!uK%!v@0!|X=g!|X4!'2F&SFk!vF$i!s+$j!|X4m!|X4!'/@4!wZ0bQ@nO3SFl!wQ<_!wQ&!',|\!s6$C|!w?9!'-F/SFm!w?>n!w?6!'/z+!'9=&Fn!w?/n!u9%!w?2!uU-`!uU&!',j\!uU%!#;A9!'-4/SFo!uU>p!uU6!'/h+!'9N&Fp!uU/p!u9%!uU-!yl=w!yl4!''C&SFqQ!#?<$!u-+!6Lv'F!/`w+SF!--^$eQFrO1SFt!z=3!#?}%!&X]3b!&2R'bO!&X]+Fu!zk3!&X%7!6LV5SFv!#8n4!x?'b!x?&d!x?Wa!x?,]!x?9a!x?1w!x?<!x<6!'&b+!'7g0e!tyWb!ty+>v!ty9b!ty1!#uQ=Fy!yk/yp+06c!yk1!u=/!'1%+!'7x$WO1SFzp!'11,SF{!'7x&SF|!sd@!'$$e!u{%!#O~9!'$J/SF}!u{>~QFD!u{+~!uF%!'8NJ!0f/%6!0f/1>Q!v7%!0f$&SG!#kt%!'8Q$F{!'8Q/XQFz!'8Q&W!'8Q2X!'8Q'FzO!'mu/G1!|B&!'8T%WQ!'8T+W!'8T$FzO3SG2!'&S%FzQ!'8W<!5Kl%6!5KN$SG3!uC+!'8W%!5Kg&pB!'8R&Xf0O6SG!v;<!6VS%6!6VS1?!#45%!6VL&SG5Q!'8PE!/WS%6!/WS3!st%!/WL&SG6!#5'2!/WO'G7!#5'+G!6e'$eQG7O1SG9!#5'Jh!#5''h!#5',G:!#5'G!/W/5SG;!#5'-!'7%4!wP/!ub&!wQ'SG<!ub3!5P='G=Q!'6l'G>!ub'=O1SG?Q24Q!'6X-!'6N$!#Q,%G!-Sl,!'5Y4g!uu+g!uu/A!sy$!'5?,A8Q8]O3SGBQA:O2SGCO2SGDO2SGEO2SGF!$Up'GG!'4g8!5P]5SGHO2SGI!'4g&G>QGIQG=QADQ@~!%6^t!$Zm,74O1O2SGJ!#D~$GK!$YF%GJ!%6p<76!%6p:GL!'2w56!#F'&GM!%7&$GN!t3'M!'2z:!/FD'GO!%7<6GP!'3$+7!$YN'!%6&$!s;'!'3$7!/FH&!sv1!'3$l!'2pD!'1]D!'2I,!'/?nALQAN!$sB+GQQ!'-B]@O!'-B7@O1fIfkp+057!xi%!'-BSSG!%+1$!%jJ}!s+$[!#4H$3G!}#$GQGHQG?Q:5QA2QGFQ!'>l7j!#=jVg!#=j+y!#=j8g!#=j/G!#b,=GTQA@QFF!'?=+!&M+&Q!'?<'!&M>'2SGUO6QA!#;m&!sQ+!'?H,!&Mk+!#;E$QGUQ!'?D$SG!v^$3E!v>$@QGE!v2&!#6S$9qQ!t[,g!t[+Q26O1f=Q2gO1SGW!ta+!#7'$2SGXO6QG@!t`+!#p7$!t_0!#7V%!t^%SGYQGX!'A1%gO2SGZf0!&3'$!th&AQGD!th'5!th4j!th,!#89/>yO2O1SG[f=Q2jO1SG\!tz&G[O2SG]!/:-$!s{%G[O3SG^!u',!#;{/!#TC'h!#4b'_!tB%!uL0!#9c-i!#9c'i!#9c+!#?f%Z!uc&jO2!wM%`!uc,A7QGC!uc'6!uc4n!wM5nO1SGaQ!w=$A7!w=2!vz/n!t='b!vz-BQA:!t='8!t=4p!t=,8\O1SGcf=Q2pO1SGd!vk'cO2!vh,8QGcO!'Tl&G!'Fh/8]!z@+!#Dp,GcQ8]!#Dp&!+3g2Gc!#Dp'8]!#Dp/!uI&pO2SGe!yE-!u@&9!u@4u!u@&2|f=Q2uO1SGf!'Hr&|O2SGgO6QA:!'Hr&|!u0/2|!|J,g!tH&u!vk'h!tH%!%gU&!#E;%F!';@+Q!';;$5!';0-!sJ$!';&%SGi!sa,!':~+!s2$!':v%!s+$K!'9mF!':gD!sL$!':ac!tl$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!#U@/!'/=$!'-t$!'-l-!#FB$A\!#El2!'+K2ei3d4Hneg!uH$d!'9s$!#>^+!-\S$!'+\y!'+J'!'0O'!'+6>GjO3SGk!'+65!''e'!&_V+h!sJ4!'&h,36QAkQ!'&V/GlQ!''Q':`Q1XQ1bQ8nQ:Z!'+:$GmO4SGn!sK,Gm!'+K8Go!tH3!'+K$1h!'+K%AbO1SGpO4SGq!tB066Q1bQ9:Q68O1SGrO4SGs!#|_'3SGtO3SGuO3SGvO3SGwO3SGxO3SGyO3SGzO3SG{O3SG|O3SG}O3SG~O3SH0Q!'&}~!'&}4!'&k'!xD,!'&W=H1!'&WNH1!'&W/H!{/'!&s42Gj!'&W/GkQ9?QG~!'&W/Gj!'&W,H3QH3!'&W1Gj!'&W%H4!sn,AeQG}Q!&|wKH1!$O-$H5!&|wDH1!&|w@Gj!&|w/GkQAfQG|!&|w1Gj!&|w$H3!&|w3Gj!&|w/GkQAhQG{Q!&yEKH1!&yE>!wT?!&yE-!wT&zQ!vv0jQGy!&yEHH5!&yEDH1!&yE@Gj!&yE/GkQGlQGx!&RD52!$Nq,!&y@5bQ=hO3SH6!&yC<!&xODA!$hkC!%C\D!&vWf!&uc,!&WK$!$M']!&u9<9NQBAQBBQBDQBFQCa!#Ms1!s+5!&9lCQ!&s#25QH3!{t'lO2!xl5Gl!xl1nQGw!'5f-1YQ1bQ1nQ1np+06F!'5[%1n!s+$!$N2$n!'5M,!19E%n!%0p$1n!/7B/F1O2O2SH7!'3p$1nQH7Q<bQ1i!$D6$!,|V&!s7$!$j\%Q1c!sF'SH8!s}&!s6'!%uy-<h!sn,!&x\&26QH!$dn$QH9!,|U/Q<k!sU,!,|C,!sU%5QH!-+~$!sU,o!sU,!,{k&H!%w6$!sH'r!sH69Q1i!sH+H8!s:&!%9j4Q!#Xo'!%9g8R!#7D$!+~+&!%5&$H!/}B&Q6q!s3,!v//!s;&!%9a>!#O_$H;!#KP$H!/}#%H<!#XD/Q<kQ!sI&!%9[>T!sr%=!sr&!%J&%H>!vi4!sI&!&:~;U!so%!%8}%!w'1!s<'!%9a-!&>r%QCe!sP+1c!s<+2QQChQ!%9/-!-/~'!%9+1YO!%9+6!$%`&O2QFb!w#1!sG1!w-&<BQ27Q<A!va4!sT%!-Of&!vh0Fh!vK%Fh!vK4!s\%!-OC'!&9b4!-P''2!,JT5\!s^4<D!sA&]O!,JE5!&=V&!vT$|Q!$b6~!$b64fUQ=!8\:%!,I~'!%d\$!$b=3!$[sD!$b42S!%5I3YO3SH@!$bB&!,GA'^Q=iO3SHA!#C/%!#:n$!%8N@vO2SHB!%8N'!%63'EYQEV!sn'!%8N:wO2!tS,!&:i1SHC!tJ3!%7L'!$dW/k!t4<HB!s/&D:!t+5D!vF4!u1'!&<\'D:Q!v&8!sX==]!va&E!s[3!t>+!uM,!wg4H@Q!s_0!$f_+!s$/!%t\L8!%70,!s2/!%t\%8!sV0!%:3&8!,Ib$!sC1?9!ss;!%9UD!tT;!s21!sU%<T!t&3!&>7~!&>71!,Jb+KO2SHF!%/\M!&;gE!%96;!%0%B7C!$^V+!%2Y\v!$jQN<U!-/m&hO2SHGO3SHH!%<@66O3!,CcP!%x7f!/g2:!uNE9aQ9`O3SHIQ!-V:-!saA!-&v$!/ax'!wIF!st?HF!%4&/!ub[!%y4;!uAG!/i5D!,R@B!so&!/h_N!u@Q?!-~sA!x0%!u@FE\!soH!/jye9bQE^!%~7^!%=pG!%kD;!%8k/!tq;GQC8O7SHJ!$uJ-!s$1!$uXn!$uF6i3e4__p5!s4$ei3f4__p6!s4$fi3g4__p!t:$3g!#A+P!,Kj68!,Kj1BFQ24Q!-GA&!#B@%!s_'!%l&$1h!&D}+xf4!,Ka1DF!%73+DEQ9f!$l?%1Kf8!/n,$HK!s-$!&$_$5QDGQHK!t5$?P!sU$!%7[&;O!%mF&;!&E/$H!&>x+4fAQ25QHL!/kv+!/lQ$C!t=,;!t5$!tB&M!sa-D!sa$M!/lY8<!&gE&!1g%%EqfH!s0&pfJ!s0'Q27f=!#I;/!s+n!$ybS!$yP6!s+$e!s+$f!s+$g!%8M-4!#|b&!&'=%5Q4OQ4XO!$%0&!s1$9jQ!&F{0!#}5-4!&G$/^f_p+026p+02:p+04cp+04gp+04kp+05Gp+06jOL!#W%-!s+$!%p_~!%p_~!%p_U!/eDD!#a~0:`O2SHNQ1X!#`XDGmO2SHO!#`[>Gn!#Zm0oQGv!'aW51i!'aW~!'aW<!#Ay$!0&w&SHQ!#:3AP!'aL`!#C=$RO2SHSQ27QHR!$yaE!#eQGO!#fzUGo!#fz3u!#fz/GqQGt!#_c/!0a`/!s/+f!#_l&!s@+!#_r'!sI+!'nG2A~QB0f!6HQ+!'lx4!ss+!#`,&!s7-!#T,1Q!#Sm=!-Ts%!-Uv$kO2SHT!&/;2hO3SHUO!'alG9Sf4!&/3$!&|h5!'aO$HV!#M3B!&A'y!%nk$tO2!%Qs/Q9cO7SHW!#Au\=|O7SHX!sgZ!+1JB!}C+!#L,$82QEeO3O!-ML1HY!#BcD!&~O,!#B$-!&~OzG!%lB&6tf3!#@`$SHZ!#=n/5!'`F&H[f7O2SH\Q24QAU!#?I%3Q2HQ1kf!23W$3jO2SH]O2QCbQ24QCa!'`\$!#>/I!#kSC!#=?$f0QBGQ4SQ6w!#<H%!2%J'!#cr$L!~8/7p!8<g%4Cp!-yu%6B!-LA0!#9XLH5Q1h!#9MEp!#s#@Gq!#9J0!#|{'!'{~/!3+W%Q68p+02>!#4P%68Q!#4J'68!0#'q!}6%8O2SH^Q9wQH^O!%5MA!tW'Q68!0#1668!#5S'!s1$!ttK!%^0[!u$-!#;N?^!'I//!/~VF6!/3~%68!{6&!/~SR!y[+NQ66!y[Fr!y[Bs!'go+Gk!'go4!'gy8G!$-+'=QH0O3O4SH_eQH_!'gy4H1!'gy'Gs!s/'!$,0&!$,['!$,m'!$-B'GlQB!'@H/SH`!'gv2H1QH`O4SHaeQHaQ!'`g~!'`g%!#<j'!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`S>Hb!'`SGHceQHceQ:gQHbp!'`S+HdeQH!/}h$!'`S3!'_|$!'_I1!#Bd'2SHeQ27!x^,:nO2SHfO2SHgQB~O2SHhO2SHiO2SHjO2SHkO2Q!'^D'HkQ!']?'HjQ!'\4'HiQ!'Z_'HhQ!'R3$!sx$!s/$eQHf!&j?a!#?d<9!&w$-!0P7D!#>=%!#>'%!+I:&!/i3%Q!0Ot6f0Q3t!vQ+p!/pv=!#F0MHTQ=^O3Q!#Eo>!#E@f!#DGD!#D$[>2Q!#C=F!#^z<D<O7SHl!sg+:~!#C\oB!%TV?GQQHZQH\Q24f9QH]!#Y|$Ca!#[i$7f5!/k=0!#Buap!%jK&C:Q3r!#B~>O!#B~-:p+01Tp+04F!z6$p+06EO=!z;/O4Q!'ZI-!'ZK~Q!#8x-!'Z7>Hm!'Z7$Hn!#>T$Hn!'Yf9Hm!'Z7$Ho!sO&o!sO>bO2SHp!sO&p!'Z79Hm!'Z7$Hq!sO&q!'Z79Hm!'Z7$Hr!sO&r!'Z79HmQA!tI$s!sO&s!tr=A!tI$t!sO&t!'Z`8O2SHueQHueQ;KQHmQ!%EoU!'ZQ+b!/d\$HvQ!'ZL-O3SHwO2SHxeQHx!'ZNn!'Z<'!xx,!'Z$BHyeQHyQ!'Z$~!t[,!'Yl=Hz!'Yl$H{Q!'Y40Hz!'Yl21h!'Yl$H|!'Y4$H}O4SH~!s^5CTO4SI0!swA!$JE$5PO3SI1!sw%I2O4SI3!s^A!$Kt$;[O3SI4!s^&5O4SI6!'Ze$I7O2SI8O2SI9!'Zo~Q<=QCXQ!'Yn'C[Q!'Xg4fFO3QDXQ!'O2~!'O2$pB!&iI,!'+E6H!+O=$SI:!&Uh0I:!&Uh3Hz!'+E=Hz!'+E'!s1%!&UL3H{eQ:5QH~QI9Q:5Q<?!'+:~!'+:6!#ce'!'+:]1hO!#W%-!#A0'Q!'+&1!''Z6H!+K:%I;!sm&!w2';!''Z3HzQH|!&Yt5H}!''Z0Hz!&Yq+H}O3SI<!wK+I<!wK6~!wK$I0QI8Q:5QDRQ!''<sDTQ!'&M'DVQ!'%m4fEO3SI=!$qJ+D!vq+SI>Q!&rA~!&rA/!&^`6H!+J-$SI?!{v2?!{v7!&^`-!&^R0HzQ!&^D&!s1%!wQ4I0!wQ%3QI7Q!'0,'67!tA%5Q!$=B$!|-a!04]QXQ!00j%!#Z^$6O2O3SI@!|DW!04I+JQ;7!sr%2!#JO8!++C+h!#JK9!usZ!03SI!um25PO!-{OX!up';!yI&;7!sr$!x6$!up8!+-d,!up2!zV8:`O2SIA!vj&!zV'A!t3,!zV,I1!#3B5I2!#3B<I!xX$!#7g+I!#7g5I3!zo%6!'7v/1JQ1n!&6}$IC!te+1n!|=,!#3e~VQDWQI=QI>!'mUb2!'5CF=q!$?A&!&wg@!$>&'5!$>&g!#:zFH!$6n2!'4JF!$:Kf!#Rs[<[!'3LG!#RT,!'1d0!$1~]!'ncF!'1P/!#=F%!'1P+p!'1P%H[f8O2QDDQ!'nJ$<O2!s^,6!'1?P!$,OB!'n?;h!$+}0E:!$+\1!sG$1nf:fRf!+oK$p+05;p+06^O>!#4#,!,29~!,29J!%&r%!$\+&mO2SID!'0O+!$\/+m!$\{+!sN'E!$4x+SIF!$\#&!sA$G!'0O/IE!#Q/$IE!'0O0IH!$\,&!s[$I!'0O/!s[%5QIE!$Tx/SIJ!$\3&!s[$K!'0#+1n!$Th,SIL!$\9&!sN$M!sN,IE!$\<,SIN!$_l%IEQ!'0O~!'0O~!'0OT!'/`,!'-wf!'-X~!#rY$H!'-X:!'+=~!'+=8DmQ!'+%31hO2Q!''w-!'&pkQ!'&8~!'&8~!'&8h!#B{7G!~1$O!#JS1O!#JS6I4!#B{65!#B{=5O3SIP!#B{+P!#B{56e!+WX/!'&6-HzQ!'&61H}Q!'&6'!s/%I2!s/'5!'&H'O3O3SIQO4SIReQIRQ!'&L~!'&LT!#]_'!'&8|IS!'&85!'%l'D|Q!'%u::`Q1X!'%u&IT!sN<Gm!'&r2IUQ!'&r=1h!s{+V!tK?66!sN+W!''B$IXO3SIYO3SIZO3SI[O3SI\O3SI]O3SI^Q!&Pj~!&Pj%E!#j93!&PD>I_!&PD;I`eQ!s&'!zS%ISQ>RQI]!&PDAI_!#Yy%a!&PD1IbeQ!s&'!sx+D{QI\Q!&?%@I_!&?%;IceQ!s&'!sz,|QI[Q!&:S=Ia!&:S1IdeQ!s&'!sm+ITQIZ!&R/+4XQ4U!$wy%F1g04=\SIeQF2Q!&>0`!#S?@!,Ty$6!$\a$If!#VB51X!#VB$g!$/tG!sc%Ig!&>~+!s7%f!t0&h!$D]RQ1Kf0!$PQ$IiQ!$Pf$0!0dW$Ij!tk$SIk!#7U+k!$x3$1JQIi!s\&lO!$E'/2sp!$E+3!y3A!#Td$m!$I}-O2SIneQ!s&'!xB,UQIY!&WK2IC!&WKaIDQIFQIGQIHQIIQIJQIKQILQIMQ!#E?1!&WK~!&WK~!&WK~!&WK=!&VQ~!&VQ~!&VQ~!&VQ,HG!&VQ~!&VQ~!&VQO1h!&VQ~!&VQ~!&VQ~!&VQ~!&VQ~!&VQE!#8>AGm!#>K9oeQ!s&'!#8@+VQIX!&VN3!$Us$!&VF$!#=Xc!$Z$B!}f%HP!&Tb[HS!#<,%HR!&TbJ!#A2>!$LF,O2SIpeQ!s&'!vT,W!&Y|-!#A2%!$Km$F1Q!#A,~!vP$!#@w$!#o}'!#@aG@!v}+!#@SU!#@I$IjQ66O2SIq!#@?+q!w8%!#@4^Im!$I|-O2SIreQ!s&'!&Xr$IS!,2=5!&KB'I_!#M7&QQI^O3SIsO3SIteQIt!&Xz%Is!&Xz:!s%;F!22+$!s$2SIu!&YG8!s/?!/&$+!#R0&vQ!&YF;!&Yb>F<Q!&Yp3!~L$!&Z<AGp!sJ1!s<&rO2!&ZO,!tl,w!&P0+Hw!&ZW`!&ZE'!#N-'!&Z13IQO5O7Q!wz%xdQIx!&Z11IuQIvQIw!t^&IQp!&Z1^!&Yw'!t`,!&Yc0Iy!&Yc=!&Y[=^!s4+!&Y[s8oQGpg04?7Q6!,Gj%2Q!&XY=IzQ!&XY`HvQ!&XT-!&XV4H|Q!&XV+!s/$I1!s/'4Q!&Xh/!se$!&Xl<IWQGr!&XP4IVQGp!s=6U!&Y'<ITQGmO4QFH!tG+9SI{QH`!#3~&!&Y&5!sF$O4SI|!&Y&4!~J%!z:%!{x5Iy!z{&SI}Q!&Y&+I|!&Y&<Is!&Y&}!{6,!&Xn=I~!&Xn8!ua/I}!&Xn:I~Q@6QI{O1SJ0!&Xn>J0!za$36O3SJ1Q!&X`?I~QI{!&452!&X`4I~Q@<!tJ&!#@j$@>QI~p!&X`&!s@%3O!&X`~!&X`:!wA,!%uE=J4Q!vS0J1Q!&X5?J4!v65!&Ws5J4Q!v-,J4!sb&!u~9!u|0!&WKF@!97;%!&WH:_O!&WH'J!3|0%!#KK%!&WH~!s6$!&W6'!wC,!&Vz=J6!wC5!&Vl>J6!zS6!&Vl4J6!wC/6!sb&!wC3!um0!&Vlj!um,!&VX=J7QJ0!&VX,J1Q!&VJ?J7!um6!&VJ4J7!um/7!sb&!um1!z&1!&Uz9!z&0^!z&+_Q!yd3!&V2|!&Ux'!vo,!&Ud=J0!&Ud,J1Q!&UM~!&UM1!tn,!&U9=J8!x/6!&U94J8!x//8!t}%!x/4!u[+!&Tz~!wK%h!u[4!&TT=J9!u[6!&TT4J9!u[/9!t}%!u[0!zb1!&T+9!zb0!:wS'@m!zb4!&T<7J1Q!&T-~!&T-1!v],!&Sr=J:!v]6!&Sr4J:!v]/:!t}%!v]2!&Sr}!uA,!&S^=J;!uA6!&S^4J;!uA/;!t}%!uA-!xv1q!s+$s!s+$t!xv9!-,#7!9xQ$!$lu'Fu!y83!&R8~!&R82!v],!&Q|=!vZ5!&Q|~!te1!#vu=J<!wu/<p+06c!wu0!&Q,~!&Q,6!u+,!&Pq=J=!&Pq,J=p!&Pq8!&P23G1QG2QG4Q!&M71!&LP$!&L/$!&L#-!zED!2Qs$2SJ!9b#%4QG:!zH3!&KU6!&K,$!&Jd$!&J\:!t?8g!{^,SJ!s_$!&JH8_O3SJ@!&JH$JAO2SJBO2SJCO2SJ!17C'SJEQGHO2SJF!&Iw,JF!&IwzGKQ!&Hv'GNQ!&Gr4f]O3!$U>+GO!vb,!&By~!&By9!v;$!&By+JD!&By~!{^-!&Be>JGQA@QIz!&Be8!&BT&!&Aw-J?QJC!&Aw2!sm,!&Aw,!z-/6qQ>y!&Ln%O1SJHQ!&B1'JH!&<H-3QJHO3!&@/,!sk1G_!0q#&JIO!&@#2!{G8i!{G,!wQ$Dg04@?!vX$!t/%vQJIQJ>!%yW&!8te%Q1v!%m30Q!#r41!$xz'H6!%?U@C_!%f=1!$Nf+=p!1;-0!$N`D!'jfD!#gu??EQ!,x;-!$MPY!#i$@!-Y]32m!-Y]1!,>1]Eg!$Ns1!#j[D86Q?E!#yB$!s7,A!%e%,!$Adk!y>8!&&h-!#xF'4f5O2!s/%6!&Y9/!#x6T!,W4+!$NN'j!&R17!s=$!{}+jO1!|`%!&Ik'j!%wF&6{O2!|W+fUf^p+04ap+06`O!#x_$!#m,&8Q!&L35JB!&L32!~|,!&L3&G[QG\QG]O6QG^Q!&J71JA!&J72!sg,!&J71Q!&J0,!&If-J@!&If5!sl,!&If-^O1SJJQ!&I_'JJ!&I_0JJ!#4='JJ!#3w-8_O!&I_5JJQ8_!&I_&^!&I_1JJ!&I_+_!&I_0!&IU>!u/,!&IU+QGfQ!&IC&!&Hk;!&HA~!&HA~!&HAy!#B\-A[!#B?&A\!#B?2!&HQ5h4Hpos!uX$hf0O1n200213D!u3%2!u<$!s'$i3i2b!u;%i!s+$Di3j4Hsxn!s4$jQ!-\yHXp!-\y=k3Hn!-\z$k!tZ$1!tY$12!tY&13N1112}!tM%!xb$0Q!-TWE!3nh%6!3nh86!3nh$6!3nh9!2sl&3SJ!:6$3J!:6$D6!3nh>6!3nhA6!3nhO6!3nhCei3l5RD15!'rt$li3m3HwL!s3$mi3n5Hw3!$+/$3ni3o4Hle!xL%oi3p4Hbsu!wc$pi3q4Hw!$2q%q!{Y7!|#/i3r3Hs!|T%r!sS?212|i3s3C9!#36$si3t4C!t|'t!s+$Wi3u3AM!%lW$ui3v3AM!%lr$v!t%+0!tV;w3AM!%mU$w!sSEx3AM!#3v$x!sSEy3AM!#63$y!v,Ez3AM!vZ%z!sSE{3AM!$7$${!sSE|3AM!$7[$|!w/Bxi3}3Q2!u&%}i3~2Q!ta%~!t4D402Q9pB0140!sRE13Q1!sS%1!#6?Bi422Q!x:$42!sRE32Q!x9$43!sRE43Q1!yH$44!sSE53Q1!tT%5!uUE63Q1!tU%6!sSE72Q!tT%7!wcD483A!1RO$48i493Wao!s3$9i4:4Wlbs!s4$:i4;3Ww!s3%;i4<3US8!s3$<i4=3L7!xA$4=i4>4L14!{4$4>!uyE?3L48!sS$?!sSE@4L16!sT%@!sTEA4L17!v}%A!sTEB4L18!u,%B!sTEC4L15!ui%C!sTED4L16!s4$4D!sTEE4L12!sT%E!sTEF4L12!v2%F!sTEG4L13!v2%G!sTEH4L19!u\%H!z2EI3L4!u,%I!t%EJ3L6!w4%J!sSEK4L11!tV%!-wQD4L4L2!s4%4!-wRD4M2L!sR%M!uXEN4L10!u+%N!t$EO3L8!w_%O!sSEP3L5!w^%P!sSEQ2L!t#%Q!sRER3L8!uW%R!sSES4L22!uW%S!sTET4L20!tW%T!sTEU4L2!#5D%U!sTEV4L2!#>4$4V!sTEW4L2!z:&W!sTEX4L2!w3&X!sTEY3L9!sS%Y!y8?!#6J$Z2G!u'%Zi4[2G1!s2$[!s^+0!s^8|i4\3_H!s_%\i4]3SST!s3$]!zRE^3SPB!sS$^!sSE_3_H!tb%_!sSE`3_H!vr%`!sSCpB013F!syEa3SSS!sy$a!sSEb3RTC!sS$b!w?C!#HiE2!53/%2!53/82!53/$2!53/92!53/'J!<-g3JL!#HiC2!53/>2!53/A2!53/O2!53/Ce!y~'c2A!{?%c!z_?!wS%d2A!#?c$d!sRC!yu2!sL?!ynle2A!{=%e!sREf2A!{<%f!ylg!3P{%2!3P{82!3P{$2!3P{92!3P{'J!<0E3JM!ylE!3P{>2!3P{A2!3P{O2!3P{Cei4g3HHIpB214gi4h3Hfl!s3$hi4i3HKF!s3$ii4j3HIN!wH$ji4k4HOU!#5C$k!zDEl5Hstrm!sU$l!xYEm3H!#5r%m!sSEn3HHD!sS$n!sSEo3HPV!sS$o!sSEp2HW!sR$p!sREq2H!#5w$!#RJD4r3Hsp!sS$!#RJBxi4s2H!#6K$si4t4HGR!vd%ti4u2MF!s2$u!tAEv3_H!#3:$v!sSEw3_H!#3;$w!sSEx3_H!#?`$x!sSC!y>Ey3_H3!ss$y!sSC!sL$\!syEz2Zs!sR$z!sxH!#<NC!sL$!#5We2!sr'yi4{2MP!s2$!#TnD4|2M!z#%|!txH\!sLH!ul~!ul1!u:%}3Hsc!sy$}!sS'1!{g<~4El!3U;$4~i503Eh!s3$50!xjD513Ew!sS%1!sS=i523HS!z4$52i533HRZ!s3$3!t/E42HB!sR$!#V3+!#DY8xi553Hsn!sS$5i563H!uJ%56i574Hstr!s4$7i582P8!s2$8i593P!#MV$59i5:3HRG!s3$:i5;4H2!#T/$5;i5<4HSPL!s4$<i5=3HA!~x$5=i5>3HDI!s3$>i5?1X!s1$?i5@1m!s1$@i5A2m1!s2$Ai5B4reg!th%Bo").
Qed.

(** * the four _tr_flush_block returns: strstart's shadow byte (s0), then the common point. The block addresses are
    word parameters fixed by the disjunction: `waddr! (f + k)` over a VARIABLE k makes vm_compute normalise Z.add
    under a stuck match (ds21a / ds21p,             every statement of that form ran past 400 s at 11-14 GB) *)
Local Ltac fr_ret dir :=
  run_gen [(8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880)); (23, ELit 2147450880);
           (2, EVar 33%nat)] 4%nat [dir] [RVal (ELit 0)] (@nil (nat * Z)) (@nil Z);
  try solve [spill_rd | region_sep | bcond_close];
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms | fr_weak Hfr]
  end.

Lemma fr_retL : forall (k1 k2 : word) (dir : bool) regs m1 m X,
  (k1 = ((waddr! (AddrA.f_deflate_slow + 0x15b0)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x1644)) : word)
   /\ dir = true)
  \/ (k1 = ((waddr! (AddrA.f_deflate_slow + 0x163c)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x1644)) : word)
      /\ dir = false)
  \/ (k1 = ((waddr! (AddrA.f_deflate_slow + 0x161c)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x181c)) : word)
      /\ dir = true)
  \/ (k1 = ((waddr! (AddrA.f_deflate_slow + 0x1814)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x181c)) : word)
      /\ dir = false) ->
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 8 = zw ((S + 172) / 2 ^ 3 + 2147450880) -> getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs k1 m s6a_rom) (mkst R k2 m s6a_rom)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros k1 k2 dir regs m1 m X Hk HDI HAF HSPL P8 P23 P2. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  destruct Hk as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]].
  - fr_ret true.
  - fr_ret false.
  - fr_ret true.
  - fr_ret false.
Qed.

(** * the two common points (f + 0x166c / f + 0x180c): block_start := strstart; strm = s->strm, s = strm->state; to the
    inline flush_pending's _tr_flush_bits call (ret f + 0x16b4 / f + 0x1854) *)
Lemma fbits_blkL : forall (k1 k2 : word) regs m1 m X,
  (k1 = ((waddr! (AddrA.f_deflate_slow + 0x1644)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x168c)) : word))
  \/ (k1 = ((waddr! (AddrA.f_deflate_slow + 0x181c)) : word) /\ k2 = ((waddr! (AddrA.f_deflate_slow + 0x1864)) : word)) ->
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 18 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 9 = zw (S + 172) ->
  getr regs 23 = zw 2147450880 -> getr regs 2 = zw SP ->
  0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs k1 m s6a_rom) (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ getr R 10 = zw S /\ getr R 8 = zw S /\ getr R 24 = zw strm /\ getr R 21 = zw (S / 2 ^ 3 + 2147450880)
    /\ getr R 1 = k2
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 21; 24]%bv = false -> getr R r = getr regs r).
Proof.
  intros k1 k2 regs m1 m X Hk HDI HAF HSPL P18 P9 P23 P2 Hstr. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56.
  unfold cell in C172, C0, C56. rewrite Z.add_0_r in C0.
  Local Ltac fbits_run X :=
    run_gen [(18, EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); (9, EAdd (EVar 32%nat) (ELit 172));
             (23, ELit 2147450880); (2, EVar 33%nat)]
      30%nat [false; false; false]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 32%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0);
       RVal (EVar 32%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63)] [ds_strstart X; strm];
    try solve [spill_rd | region_sep | bcond_close].
  Local Ltac fbits_fin HDI HAF :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      di_fwd HDI M [KBlockStart]; af_fwd_rec HAF M;
      exists R, M; split; [exact Hms|];
      split; [eq_DI; reflexivity|];
      split; [the_AF|];
      split; [intros a0 w0 v0 Hc Ha1 Ha2;
              repeat (apply cell_write_other;
                      [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                      | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
              exact Hc |];
      repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
    end.
  destruct Hk as [(-> & ->)|(-> & ->)].
  - fbits_run X. fbits_fin HDI HAF.
  - fbits_run X. fbits_fin HDI HAF.
Qed.

End Walk.
End FXG.
