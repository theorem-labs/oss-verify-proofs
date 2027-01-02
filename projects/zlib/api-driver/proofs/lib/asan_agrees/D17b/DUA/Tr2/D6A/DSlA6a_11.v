(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 3e629201925a90399f8aa20999033430 *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   literal arm's FLUSH_BLOCK_ONLY(s, 0): f + 0x6d0 -> the _tr_flush_block call (buf = block_start >= 0 ?
   &window[(unsigned) block_start] : NULL, len = strstart - block_start, last = 0, ret f + 0xbec), and from that return
   block_start := strstart, strm = s->strm, s = strm->state -> the inline flush_pending's _tr_flush_bits call (ret
   f + 0xc48). Kit: DSlA6a_1's (               ). *)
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
Ltac2 kr_t_DSlA6a_11 () := KReplay.lz_vm "#%MKC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp6HREGSL!z>25Logic2eq00C8!z6UPropExec4getrK!{dD!|y>1Z!|r/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!w<83and00!s^<2le!vM@1C!#3/q;ds_strstart!td>!sB=3opp!tcs>ds_block_!tf%!xRX7BitsLib2BR!|bg6Segs6a8s6a_segs!#6PqF!z#>mul!w$wlit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrmI!#3,>0!wFx_!yA$!t$r<ds_hash!t'$!#:G9x00I!~bU4LibA5ExecF7mstepsF!#;7amkst!#3Rm7s6a_rom!#56U3D6S@DeflSlow6_6_free7fb_bufp!svk6fb_len!#F<;4bool00!#7EX9!#<q$Tac6reg_inK!t5<list!#>g3!sF31K!tuA2!#9<`6BR_ou!#:%Y8DSLayout;dsl_scalars!sqb:dsl_arrays!}If9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#DW7notK!#PFB2!v2`5cell!xUc8p!#=/%!t{<3na!}u?!sE$!#FVf6ZIface7arr_len!sxrge!~[c6p!#?O$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_inpu!#<Og<DeflBlkApi6a:zsl_outA!#T]h!#Ff+6RZmisc!s{q3CST!uyt5rod!uts3GDo!#Kz<sub!t=q<region_facts!z'b6zp_ou!#R2<6of_natC!#6};length!#G1r:cs_out_!#KTu<cs_avail!#@S]!v\'5zp_in!tps8cs!~^m!yM,5dsh_K!szq9dsh_flush!#b1q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!}C&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#C#^!{J'8z!#Co&!#eefRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#I\75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#niA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!#Qc_!w-$!|7k7A_SHGOT!svpVAR!#70kSHB!wLg7TrApi6a6ubt_S8!#B9qUBT_!#nu<6modulo!#=cY!#bk,1!#bk$wf_wsz!suolbs!suk5wf_ao!v~q8apart_ijI!#{i<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#9w2Peano2lt!siB5mkrelI!#Z]?!#zo34Znat5Nat2Z6inj_lt!#}~72eq01I!tN5:ZM!tY,!sw$!vl$!$/p=!#g'$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#lFA1!sxA=!sx0C!xo<4fin!#_;Y:FillWinMem5!}i$!|w,5Lists7ListDef3nth!xe=prod!#p[W!#4?'!#[4%_free:zr_!#Nc%K!tAA1!#4df4DS6a@ds6a!$'?/!t$k;!t$$!#~?%!s{k=!s{$!$-{'!#8Xc!w?%8bs!#]:$!#49?2!#3sE8!sJF5!~:E6!sIE7!~]I3!spE!#nOY!$6N,6szwrap!#l+l6wrap32!xNlle!#bc$!tpr64!tpk=!ug%_range'!#Q,76eq_in!#CB<4land!s`88!s`%_r!sb=ones!sD<9land_!sI$!#J+^<cell_read_at!$'Z^3rdn!#veC1!$J{:?!s<26BvBase=bytes_le_to_Z!v&<8ltb_spec!#8c;8BoolSpec!$>1=3ltbK!#9h96Forall02I!w3Y!}M%8sidecond!$'rZ!sn+c_deno!#hOY!$+`+3mkE!#kc;3app!t/c6NoVa!#{aZ!sm,2F!$/Cc3F0'K!x'i5K!#7Bb4expr02!snj3!snj1!snj:!w-j1K!$W1?5Instr;branch_!sXZ!vZk<!tHT2!{8c=symex!#7b$le!#?9D3!#@'H1!#9i<mod_small!#@'c2ed!#U:g!#[,$Sym6sh0_rd!#CpE3!#D~?3!shF!#D7E4!$Aw8or!#QF7!#TT:2!wxD5Psatz!t`8!sO82!tLN1!#;SB1!#:c_9scs!#:dh=!t^%_of_rev!#Xn73and!t~[!t7,7pins_okI!#3:h0!|Uevv!uJc8vb_go!#=:e8f!soj7rg!so$!#BI_6!#Tb$!#nRW!sl5!{Pa7flat_ok!#BH<s!#Y%Z!tv'sok!t/@fst!#b8=9is_nonneg!#Zv59SatDivModCZ_div!sP&!sW'!#8{:>pow_pos!sNC:pow!tKJmod!tKJ7div_mo!#NV<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Kp;:comparison!#Kr=7!sL%e!#8FJ4!#:Q=3Pol!$gCA3!t6K5!sOK7!#<VE7!#<VD5!#<V75False!#<YO3!#5Uc!#4d%!#5UV!$Xo,6acc_in!ska<rng_acc_litZC>!#BFe!$o-&13FXG4Walk3FRf!t%z4FRsd!u,}!#:?Y7!xY%F7accs_ok!sla8run_acc!$'Th!u^'5dslCA!{1c;entry!$zP$!u\a<symexF!#n>%!#;$^9sym!$|2%!#Q]j4!#?G`s!vD$!$d?W!uM8!#[Y`3run!$hX=N00!$0#@;bv_unsigned!sPA5bv_eq!#AG`reg!|Q]!wG+_reg!#EDdchang!$]#Z!sn-sr_pi!$`;Z!uJ&5sr_i!#D9ainv!vyc4s_pc!sh`9mem!#OC^!v-+_log!$%$9x01!#jx;tra!wQb6s!$\Y]!y,,:!$jr$_sub!#4ei;C3!}U%7tactics<f_equal_hel!$~@s?set!#z$w9!#y'&!$]Gg!#:J$!#msQZ_to_le_byt!#pw=7add_0_r!#c[i3!#>/o9sh_apartS!usK>Riscv!sE+8store!#37[!{O,>!#bl$!su'!#Hf2!$5:%e!$4PEe!$5^A7!$6I%!sMB9and_morph!#3+8!$73$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$81Dapp!zI<6to_nat!#HE|z!#HE}z!#Z$`!#BM%1!#zBU7CatExec6w!~H%!$>[oADI_s!#5ys!$Rl,9AF_!u/&!uq]D!$dW$_!#5I0!wWY!#~w$;sub_frang!sobA!so-_later!su`@!su/her!%5iq7DI_eqs!${J`@cell_write_other".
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

(* the literal arm's registers after the tally: HREGSL, t1 / a1 the shadow bytes of strstart / the window field *)
Definition FPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat);
   (6, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (11, EAdd (EShr (EAdd (EVar 32%nat) (ELit 96)) 3) (ELit 2147450880))].

(** * f + 0x6d0: FLUSH_BLOCK_ONLY's arguments, to the _tr_flush_block call (ret f + 0xbec) *)
Lemma litfb_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HREGSL regs ->
  getr regs 6 = zw ((S + 172) / 2 ^ 3 + 2147450880) -> getr regs 11 = zw ((S + 96) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x6d0)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_slow + 0xbe4)) : word)
    /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 9 = zw (S + 172)
    /\ getr R 26 = zw ((S + 172) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 8; 9; 10; 11; 12; 13; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_11 ()) [] "#8\Bp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Dg008:S1Ef2f1f0O<g009RS1F!s]:Q1DQ1Ef2O8g00:fS1G!sO%5flush!sI$f3O4g00<8S1H!sC%2spf6O3g00=LS1I!uM%=fS1Jf7g00>gS1KQ!vW$?JS1L!vE$1!vH+MO1S1Ng00?hS1Og00@DS1PQ15Q1NO2dO3O2g00@gS1Qg00AkS1Rg00BHS1SQ1Rp,1SQ!sz&!s}%1!s/$!wr$TO1S1UO1!s$%S1VO2S1Wg00BeS1X!s]'!tV&Y!s6$!tf,ZO2S1[O2S1\!t/-!s%J1!s%O!t?&]O1S1^O1S1_O1S1`!u-'!s$/S1a!s=7!sE,b!s,%cO2S1dO1S1eO3Q!wZ$Q1Jf8Q!wP$!u`'!vC$fO1S1gQ1OQ!w<&g!w<&Q1QQ1RQ!w,7!s%%!x$$hO1S1iO1S1jO1S1kO1S1lO2S1mQ!v\%nQ!t\%oO1S1p!y=$CBS1qg00C]S1rg00D9S1sg00DWS1tf6O1!xa$F3S1uQ!s7%Q1XQ!wh&!v;$vO2S1wO2O2Q1qQ!sk$FOS1x!sN-2!sQ&yO1S1zO2S1{O1S1|g00FlS1}f7O1O2Q1uQ!s2%Q1{O2O2f7Q!|oH!|8&:f9f8O<Q!uF$HKS1~g00ILS20!yK71!s+11!yB4hO1S2!xA122!s,%3!x[424!t2:1Q!sT75!t`=!s/$!t7%!s^56g00J`!u}=O6S27!vJ1g00L1S28g00LNS29!sV$O1!tO$7O1S2:O2S2;f:f9O;!vZ%MmS2<!w>M;f:g00O>S2=f9O1g00PXS2>!s2&R0S2?!s2&SHS2@f9O1O?!yB$Ig00T`S2Ag00U>S2Bf9O1Q2B!tr&O3!sL%Q!sG$VXS2C!sG%C!sG-IQ2AQ29!s?%!uT'O3O2O2!zy$X5S2DQ1>!s%$qg00XOS2EQ20p,3RNGg00YWS2Fp,2fxf>!}K$<!#4t0!#3J4!wy52Q1TO1S2GO1S2HO1S2I!wx%J!x77!sA%KQ1OO3S2Lf<g00ZXS2MO5Q!tY'0!tY4!y911!zs/!sD2fO1S2NO1S2O!tM;!tS'P!tS&Qf<Q2MO5O4!w:&!#4T$0!#4T,TO1!sS&RO2Q1Qp,1SO1O3S2S!sZ9g!sU&TO2S2UQ1Qg00[kS2Vp,1pf;O2!xQ-!t=5h!t=+WO2S2X!sf%];S2Yf;!u5$!sb=1!#5h$2Z!sj+[!#6C%!y3$S2\!sa<3!sY+]O2!wJ@!wP1!xX?^!sx&_O3S2`!tI<8O1S2a!sR&b!#8DB!tG%!}y$cO1S2d!t>,eO2S2f!#8C$2g!#8C$2hO1S2iO3S2j!tP;!so%k!tP&l!tP&WO1S2mO3S2n!u1<2Q2ZO1S2oO1S2p!sg&qO2Q1eO3S2rQ16Q15O1S2s!~U%^JS2tg00^jS2uf0g00`1S2vQ2sQ2]Q!s/&b!s/'l!s/'R!s/'T!s/'W!s/'[!s/'qg00`QS2wQ2!~i%!s$&S2x!s/'y!~y$a1S2zO3S2{!uK,2f1O2S2|Q1Jf@f1O2O3!#D&$i201rpB1120!#3b$!s$/i211RpB0121O2f0Q1~Q20Q24Q25Q26Q!#7:2Q2;f<f;O;Q1qQ!#6iN>f=Q2=f<O1Q2>!s,%?!s,%@f<!#6U+Q2AQ2B!s?%!#6K5Q2C!sB%!#6F6<!#6F6!tvS?f>Q2=f=!tv%!s,$?!s,%@f=!tv4=!tv>=!tv;=!tv5Q!#87,Q!#82,!#6R'BQ2Lf@Q!#6f12Q!s:&!#5R$!#4|-2UQ1QQ!#4_%?!#4_22X!sD$Yf?!#4=+!#3`$!~C%!|w%!|D%2r!zZ$!z$'!yw%D!yw/!yr;!ym-!wIOAf@Q2=f?!wI%!s,$?!s,%@!t~$!wI1@!wI>@!wI;@!wI6!s{/A!s{>A!s{;A!s{3!xDDFQ2LfD!xD6D!xDGC!xD<C!xDZH!xDR!vN+C!vN>D!vN;D!vN4!s]/E!s];E!s]1!w'DJQ2LfH!w'6H!w'GG!w'<G!w'ZL!w'YCfG!v0;H!v01g00aQ!#7lCJfIf=!#K:&bVS2}!sY/fJ!sR'fIO8!sK%caS2~Q20!sB%fI!vX$g00dkS30fIO1!s5%fBS31!sM'p!sM,gKS32!tY+fJ!vY$g00hRS33!sz%g00iVS34!vt%33fJg00j^S35p,1pO1Q2;O3!#Up$kkS36!vv$A!sw&0O1g00lDS37Q1@O1S38O3O1S39Q!sP'!wB$1Q!s?%!#;c&21x!wL$!wH2!x-$!v21K!v2+J!v2$Q!v,%!s=$fJ!y_%30fJ!v$$Q!u{%K!sV&!sC%!uv-K!u[+!sf$Q!ul-KQ!ug3Q!u;/M!u;4!u65!{|DOQ2LfM!{|6M!{|GL!{|<L!{|ZQ!#9GR!wa1M!wa+L!wa/N!wa$M!wa+M!wa/N!sV$M!wa5N!wP+N!wa3N!waAP!waG!tl+O!tl$N!tl+N!tl/O!tl$N!tl5O!t[+O!tl3O!tlAQ!tlD!yMDSQ2LfQ!yM6Q!yMGP!yM<P!yMZU!yMS!w?$Q!w?$P!w?+Q!w?/R!ty$Q!w?5R!w-+R!w?3R!w?AT!w?E!tW%R!tW/!{6%R!tW5S!tF+S!tW3S!tWAU!tWB!xnDWQ2LfU!xn6U!xnGT!xn<T!xnZY!xnR30fT!w&/!tf%U!w&5V!vq+V!w&3V!w&AX!w&C!tK+W!tK$V!tK5W!t:+W!tK3W!tKAY!tK@!xMD[Q2LfY!xM6Y!xMGX!xM<X!xMZ]!xMS!vv$Y!t\&!vv4Z!ve+Z!vv3Z!vvA\!vvA!t62[!s}+[!t63[!t6A]!t6>!x+D_Q2Lf]!x+6]!x+G\!x+<\!x+Za!x+S!va-]!vP+^!va3^!vaA`!va?!sh%_!sy3_!syAa!sy<!wZDcQ2Lfa!wZ6a!wZG`!wZ<`!wZZe!wZS3fa!vL3b!vLAd!vL=!sf%c!sfAe!sf:!w2DgQ2Lfe!w26e!w2Gd!w2<d!w2Zi!w2Ue!v9Ah!v9:fV!#YXOhfgQ2=ffO1Q2>!s,%?!s,%@ff!#YX%g00lfS3:Q20fhg00miS3;!ti&!#h<%g00o1S3<g00oPS3=!s8%oS3>Q2AQ2=fg!#w'$11AS3?!s:/O7!xy$!t''12SS3@!t''YQ3<!s%$=O1O1S3AQ!sw&>!sc%Q!sr&>!sr93YS3B!sr-!se+?!se1?!se-g014_S3C!sj'5jS3D!sj%!v`&1SQ2@!sX$6!sV%70S3E!sV$!sH$!sD'4!sD%89S3F!sA23!sA%9US3G!wrMifh!sg'<g01:jS3H!sK$!vk&!u~&!uF&!sQ'5!yy/!|GDlQ2Lfj!|G6j!|GGi!|G<i!|GZn!|GS!xk$jQ!z_3!y\'!xp'=!t`$!xp+!s5&!yW/kQ!zF0!z9-j!z91j!s`6!z4:!s`0?!s`0C!s`&!z&7j!z&&Q!y}%k!yb+j!y}&Q3F!s<2!#7G$!ysNlfk!sb'<Q!yn-j!yn%!s,$!u$$!sL'!yn1!us+l!vU<k!vU1k!vU3l!vU<!s`0?!s`0C!s`&!vU7k!vU1l!v?+k!vU-!s<1!vUTmfl!sb'!vU0k!vU%!s,$!u$$!sL'!vU-!}CDpQ2Lfn!}C6n!}CGm!}C<m!}CZr!}CXn!y$<m!y$1m!y$3o!y$<n!y$1n!y$3o!y$9n!y$1o!xj+n!y$-!s<1!y$Tpfo!sb'!y$0n!y$%!s,$!u$$!sL'5!|U7p!uq<o!uq1o!uq3p!uq9o!uq1p!u[+o!uq-!s<1!uqTqf!sb+!uq0o!uq%!s,$!u$$!sL'5!{qLtQ2Lfr!{q6r!{qGq!{q<q!{qZv!{qXr!xD<q!xD1q!xD3s!xD9r!xD1s!x-+r!xD-!s<1!xDTtfs!sb'!xD0r!xD%!s,$?!s,%!sL%5!{50!u5$t!u59s!u51t!tw+s!u5-!s<1!u5Tuft!sb'!u50s!u5%!s,$?!s,%!sL%5!zQJxQ2Lfv!zQ6v!zQGu!zQ<u!zQZz!zQS!w`$v!w`9u!w`1w!wJ+v!w`-!s<1!w`Txfw!sb'!w`0v!w`%!s,$?!s,%!sL%5!ym-!te$x!tO+w!te-!s<1!teTyfx!sb'!te0w!te%!s,$?!s,%!sL%5!yEH|Q2Lfz!yE6z!yEGy!yE<y!yEZ~!yES!w8$z!vz+y!w8-{!s<+z!w8W|f{!sb'!w80z!w8%!s,$?!s,%!sL%5!xu+Ff|!tJ+{!tJW}f|!sb'!tJ0{!tJ%!s,$?!s,%!sL%5!xZEp+01AQ2Lf~!x]6~!x]G}!x]<}!x]Yp+01C!x`SFf~!v{+}!v{V!u~$p+01@Q2@f~!w%3~!w%%!s,$?!s,%!sL%5!xK&!t8QB!w=&@!t@$!t;2!s:&Q2>!s0+?!s0+!sX+5!xHGEQ2L!vm$!xK5!s=,!xNA!t}$!xQ;!sC%!xT\G!xTS!w+QD!uZ&@!tu'!$+f$1<<S3I!sG$O1Q1q!sz&!s6+Q32g01=SS3J!t1@!t#&CO1O8!w3$!si%!z8%3!s3$g01>eS3K!s\'O2S3LQ!sK%!#^b/p+01F!#kt@!y71D!y7+D!y7+D!y7+D!y7KI!y7&G!y79G!y7JF!y7?F!y7]K!y7O!sL%f0Q!xK%F!xK2G!xK'Q!xFIF!xF'H!sd%!xF-GQ!x4=I!#q&B!t`,H!t`RG!t`'!uV$H!t`/H!t`>J!#mq>!yl1H!yl+H!yl+H!yl+H!ylKM!yl&K!yl9K!ylJJ!yl?J!yl]O!ylW!w},J!w}RJ!w}'!v2%!w}/K!w}>M!#rpB!tNKK!tN'!u4$L!tN/L!tN>N!#ow<!yK1L!yK+L!yK+L!yK+L!yKKQ!yK&O!yK9O!yKJN!yK?N!yK]S!#49X!wkKM!wk'O!tv%!wk-O!wk>Q!#tdAp+01P!sf>R!#td:!xQ1P!xQ+P!xQ+P!xQ+P!xQKU!xQ&S!xQ9S!xQJR!xQ?R!xQ]W!xQY!w'$R!w'>U!w'IS!w'+S!w'+S!w'+SO1O5g01?B!#A:B!$sw'ra!#AG-,2HHO<!vS$qQ1rQ1D!sD$O2Q1r!sN&!$lo'`O1S3MO2S3NO2S3OO2S3P!sa-sp,1SO2S3Q!s5$!$oJ8!$kx1fO1S3RO1S3S!wi$!s$-S3TO2S3UQ!t=%VO2S3W!t='uQ1s!#p2'O2S3X!tB%!#pF+28Q1Y!$NH,2S3YO2!ss&ZO2S3[!u2/!#fb'!uq$!sp$!#fs&!s^+O2S3\!s[1B!s[3B!tM1C!tM-]!sm-^!sm15!sm3!#|$,!s[,_!s[1D!s[3!s7&!w:4]O1S3`!vr%aO1S3bO1S3c!t$-d!t$/g01@]S3e!yU$!t-/!s8'Q1Rg01AcS3fg01BCS3gQ2Ag01BcQ2@!uh'!uj$hO1S3ig01D>!sA/S3jO2S3kO2S3l!tT+m!tQ/E[S3n!tQ-u!tQ$!s8'!#bW$g01F`!tA3oO2S3p!s{+qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3x!#5o%PQ3x!#4`FZ!#4`%X!#4`8X!#4`IW!#4`>W!#4`\\!#MWR!un$1qQ3WQ3w!uwG^!uw&\!uw9\!uwJ[!uw?[!uw]`!uwS!un$1qQ3[Q3v!uwGb!uw&`!uw9`!uwJ_!uw?_!uw]d!uwS!un$1qQ3\Q3u!uwGf!uw&d!uw9d!uwJc!uw?c!uw]h!uwS!un$1qQ3^Q3t!uwGj!uw&h!uw9h!uwJg!uw?g!uw]l!uwS!un$1qQ3_Q3s!uwGn!uw&l!uw9l!uwJk!uw?k!uw\20!uwS!un$1qQ3dQ3r!uwF22!uw%20!uw8!s=&!uwEo!uw?o!uw]4!uwS!un$1qQ3mQ3q!uwG6!uw&4!uw94!uwI23!uw>!%0E%!uwX8!uwSmQ3qg01H9!#GrdrQ1sQ1E!#Aq%EQ1DO2O2g01IM!t'i!sN'O2S3yQ1r!s6'Q1L!%9=$3zO2S3{!tC$Je!tC]A!tC'g01L;S3|Q3L!#J<71Q!#I>$}O1S3~O2S40O2S4!$A+$MN!tPU!%6H911Q2dO1S42O!#JO243!u'0g01NjS44Q!#eA&43O2S45!s-&6Q1qQ44p,1Sg01P;S47O2S48!s=%!#Jg+3YO2S49!s='!#J4-S4:!s='!#In&3]O2S4;!s='!#I>-S4<!s='!#Hx%g01Q?S4=O2S4>!s?$!#H1'3kO2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4!yv$qQ46Q4E!}gG>!}g&<!}g9<!}gJ;!}g?;!}g]@!}gR!un%1qQ48Q4D!uwGB!uw&@!uw9@!uwJ?!uw??!uw]!%#0R!un%1qQ49Q4C!uwGF!uw&D!uw9D!uwJC!uw?C!uw]!$|cR!un%1qQ4:Q4B!uwGJ!uw&H!uw9H!uwJG!uw?G!uw]!${WR!un%1qQ4;Q4A!uwGN!uw&L!uw9L!uwJK!uw?K!uw]P!uwS!un$1qQ4<Q4@!uwGR!uw&P!uw9P!uwJO!uw?O!uw]T!uwS!un$1qQ4>Q4?!uwGV!uw&T!uw9T!uwJS!uw?S!uw]X!uwS>Q4?!tB$Q!%Y<<!#>X$+02V!%'H%1RGS4Fp+02WO!%'3$1S^S4GQ20!s;$p,1SQ47!u}%!s=,!#>T/!sB4@!sB>!#>^,!sB4!#>c,!sB4!#`b&4=!wY&AQ2AQ1r!#>i+f1O2S4H!#`3$!%@I%4IQ3lO2S4J!#dY$f2O2S4Kg01TkS4L!t,&\f4f3O4!w1%S4M!w:+000i234len'!wH$3i242P!s2%4!vL%V7S4N!tu,!$$[&EO2S4OQ3K!w9%O2S4!$yR$g01WGS4Q!w9,!uA-n!uA0RQ1rQ4IQ3pO2S4SQ!tg1!t_%!tY/XcS4T!we5!z<$!s?+!$b%0!s?-!#BP-3!#h#&oO2S4U!sK&X!#bU-o!zY'!zS5!s$'!};G[!};&Y!};9Y!};JX!};?X!};]!$ssR!|Y%Y!xF%!z}+Z!|T9Z!|T>Z!|T>Z!|T>Z!|T>Z!|T;4HQ4JQ4KQ!{x+_!{x1V!z7>Q!{e+ZQ4OQ!{M&Q!{H%Z!{H/4RQ4SQ!ssBT!v853!s?0!{#9Z!{#3!zt+[!ztS!vQ/[!x$9[!x$>[!x$>[!x$>[!x$>[!x$M`!x$1W!x$H[!x$5[!x$6W!x$E[!x$;[!x$;[!x$<\!x$P!#3tF_!#3t%]!#3t8]!#3tI\!#3t>\!#3t\!${cR!y6+]!ze9^!ze>^!ze>^!ze>^!ze>^!zeMc!ze1X!zeH^!ze5^!ze6X!zeE^!ze;^!ze;^!ze<_!zeQ!vO/_!wg>_!wg>_!wg>_!wg>_!wgMd!wg1Y!wgH_!wg5_!wg6Y!wgE_!wg;_!wg;_!wg<`!wgN!#3LFc!#3L%a!#3L8a!#3LI`!#3L>`!#3L\e!#3LZa!zL>b!zL>b!zL>b!zL>b!zLMg!zL1Z!zLHb!zL5b!zL6Z!zLEb!zL;b!zL;b!zL<c!zLO!vM/c!wI>c!wI>c!wI>c!wIMh!wI1[!wIHc!wI5c!wI6[!wIEc!wI;c!wI;c!wI<d!wIL!~mGg!~m&e!~m9e!~mJd!~m?d!~m]i!~m[e!z->f!z->f!z->f!z-Mk!z-1\!z-Hf!z-5f!z-6\!z-Ef!z-;f!z-;f!z-<g!z-M!vK/g!w'>g!w'>g!w'Ml!w'1]!w'Hg!w'5g!w'6]!w'Eg!w';g!w';g!w'<h!w'J!~1Gk!~1&i!~19i!~1Jh!~1?h!~1]m!~1[i!yh>j!yh>j!yhMo!yh1^!yhHj!yh5j!yh6^!yhEj!yh;j!yh;j!yh<k!yhK!vI/k!ve>k!veL30!ve1_!veHk!ve5k!ve6_!veEk!ve;k!ve;k!ve<l!veH!}MGo!}M&m!}M9m!}MJl!}M?l!}M\31!}M[m!yJ>n!yJM3!yJ1`!yJHn!yJ5n!yJ6`!yJEn!yJ;n!yJ;n!yJ<o!yJI!vG/o!vGM4!vG1a!vGHo!vG5o!vG6a!vGEo!vG;o!vG;o!vG;30!vGF!|iF33!|i%31!|i8!s=&!|iD30!|i>30!|i]5!|iZ31!y+M7!y+1b!y+G32!y+432!y+6b!y+D32!y+:32!y+:32!y+<3!y+Fg01Z7!#3@&g01[Qg01[l!s8'!|l$g01]>!s83^L!s\-_QQ2vg01`gS4cg01akg01boQ1<g01cUO2O1Q2wQ4cO1O3!vD$g01db!sw%1g01f;!s2&!td%fIO3!uZ$g01gSS4d!t:-hUS4e!%Tw&!s%/AO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kg01ieS4lO5Q!sv,Q4lQ!sA$k5S4m!%#P&!sF+4Q4eQ4kQ!s\14!s\%Q4mO!$eiF38!|d&6!|d96!|dJ5!|d?5!|d]:!|dS!u~'6!v<87!v<-!vL%!&Y\5!v5$!|=&!s_'9Q1R!#|%+!$@>,!$cS$S4nO1S4oO1S4pO2S4q!sK,2o!sH%rO1O2S4sQ4k!$CY'5!t35!sa/1;O1S4tO1S4u!sd%vQ4k!$eF,!sB%wO2S4x!ssD!s%%^O1S4yO1S4zO1S4{!wb$2S4|!t$1!sZ/2cO1S4}!u=%~!s,$50O2S51!tBG1Q3`O1S5!$CK+2S53!t<8!$C|$8O1S54!sT/5!t6I2Z!s[+!s]$6!vK2{O1S57O2S58!sw@!wq$!sh$9!sh-3cO2S5:!s`@3b!s`';!uW42OO1S5<O1S5=O2S5>!sp=2IO1S5?O2S5@!vG5k!wH%AO2S5B!sk:2aO2S5C!xB:!&X5+S5DO2S5E!tZ=3a!uG%F!y6;!&M6&!$Ht32S5G!s~;lO2S5H!sy$LQ1aO1S5I!sR:!w>%J!z]=11Q4n!tH3K!tH;sO2S5L!tH']O1S5M!sR:!v:%N!tH%!&NU71Q2N!vi,OO2S5P!&NE$5Q!&NE$5R!t';!zG$S!{n:!#3;$!uC'T!z3>;O1S5UO2S5VQ4kQ2f!ym>HO1S5WO2S5X!uw'1!s%R!&d2?!s$%S5Y!uj;!zr$ZQ4kp,1S!sK;0O2S5[!to$m!~WF54O1S5!#zr$!vL$]!#3b<4o!tu/^O2S5_!t1:4wO2S5`!z5=!sr1!|~$b!t}@!&[i%5!y,$d!t#;!&jR+5eO2S5!x>;2!sD$gQ4kQ5P!tF=4nO1S5hO2S5i!tA-!tS%j!t~@5<!tU%kO2S5l!sc/!s8$!wb;!u,%n!{?;G!uV,oO2S5p!tR>j!x?%q!tJ/?O2S5r!tJ;=O2S5s!sV$W!#>7-!v0/~O1S5tO2S5u!t#/!vB$v!%fj0!s$M!#BJF=!#BJ%;!#BJ8;!#BJI:!#BJ>:!v{$!#BJW?!#BJZ;Q!#@d><Q!#@D$!#@03<Q!#?[$!#?,3<Q!#>^$!#>63<Q!#=j$!#=V3<Q!#=A$!#=53<Q!#<x$!#<\3<Q!#<I$!#<03<Q!#;}$!#;Z3<Q!#;J$!#:s3<Q!#:h$!#:`3<Q!#:U$!#:'3<Q!#9x$!#9p3<Q!#9e$!#9+3<Q!#8y$!#8Y3<Q!#8F9<Q!#83$!#733<Q!#7$:<Q!#6u9<Q!#6S$!#6'3<Q!#5x$!#5P3<Q!#58$5!te6!#4b8<Q!#4O$!#4C3<Q!#4'$5!td6n!s?$p!s?5q!s?$r!s?5!~z6<Q!~g%!~[^!t3/=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V<=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V;=!{V8=!{Vb!#;1FA!#;1%?!#;18?!#;1I>!#;1>>!#;1\C!#;1Z?!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;<@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;;@!~;8@!~;c!t1/A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;<A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;;A!{;8A!{;`!#:NF!%i_%3!%i_83!%i_I3!%i_>3!%i_\3G!#:NZC!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x<D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x;D!}x8D!}xa!t//E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx<E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx;E!zx8E!zx^!#9pF!%v@%3!%v@83!%v@I3!%v@>3!%v@\3K!#9pZG!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}]<H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}];H!}]8H!}]_!t,/I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z]<I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z];I!z]8I!z]\!#9:F!&%f%3!&%f83!&%fI3!&%f>3!&%f\3O!#9:ZK!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B<L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B;L!}B8L!}B]!t'/M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB<M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB;M!zB8M!zBZ!#8\F!&4w%3!&4w83!&4wI3!&4w>3!&4w\3S!#8\ZO!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#<P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#;P!}#8P!}#[!t%/Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#<Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#;Q!z#8Q!z#X!#7~F!&@L%3!&@L83!&@LI3!&@L>3!&@L\3W!#7~ZS!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d<T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d;T!|d8T!|dY!t#/U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd<U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd;U!yd8U!ydV!#7HFY!#7H%W!#7H8W!#7HIV!#7H>V!#7H\[!#7HZW!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I<X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I;X!|I8X!|IW!s}/Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI<Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI;Y!yI8Y!yIT!#6jF]!#6j%[!#6j8[!#6jIZ!#6j>Z!#6j\_!#6jZ[!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-<\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-;\!|-8\!|-U!s{/]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-<]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-;]!y-8]!y-R!#64Fa!#64%_!#648_!#64I^!#64>^!#64\c!#64Z_!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k<`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k;`!{k8`!{kS!sy/a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk<a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk;a!xk8a!xkP!#5VFe!#5V%c!#5V8c!#5VIb!#5V>b!#5V\g!#5VZc!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P<d!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P;d!{P8d!{PQ!sw/e!xP;e!xP;e!xP;e!xP;e!xP;e!xP;e!xP<e!xP;e!xP;e!xP;e!xP;e!xP;e!xP;e!xP;e!xP;e!xP;e!xP8e!xPN!#4xFi!#4x%g!#4x8g!#4xIf!#4x>f!#4x\k!#4xZg!{5;h!{5;h!{5;h!{5;h!{5;h!{5;h!{5<h!{5;h!{5;h!{5;h!{5;h!{5;h!{5;h!{5;h!{5;h!{5;h!{58h!{5O!su/i!x5;i!x5;i!x5;i!x5;i!x5;i!x5<i!x5;i!x5;i!x5;i!x5;i!x5;i!x5;i!x5;i!x5;i!x5;i!x58i!x5L!#4BFm!#4B%k!#4B8k!#4BIj!#4B>j!#4B\o!#4BZk!zr;l!zr;l!zr;l!zr;l!zr;l!zr<l!zr;l!zr;l!zr;l!zr;l!zr;l!zr;l!zr;l!zr;l!zr;l!zr8l!zrM!ss/m!wr;m!wr;m!wr;m!wr;m!wr<m!wr;m!wr;m!wr;m!wr;m!wr;m!wr;m!wr;m!wr;m!wr;m!wr8m!wrJ!#3dE41!#3d%o!#3d8o!#3dIn!#3d>n!#3d[43!#3dZo!zW:40!zW:40!zW:40!zW:40!zW;40!zW:40!zW:40!zW:40!zW:40!zW:40!zW:40!zW:40!zW:40!zW:40!zW740!zWK!sq/1!wW;1!wW;1!wW;1!wW<1!wW;1!wW;1!wW;1!wW;1!wW;1!wW;1!wW;1!wW;1!wW;1!wW81!wWH!#3-F5!#3-$43!#3-7!s=&!#3-C42!#3-=!%h:%!#3-W7!#3-Y43!z<;4!z<;4!z<;4!z<<4!z<;4!z<;4!z<;4!z<;4!z<;4!z<;4!z<;4!z<;4!z<;4!z<84!z<I!so/5!w<;5!w<;5!w<<5!w<;5!w<;5!w<;5!w<;5!w<;5!w<;5!w<;5!w<;5!w<;5!w<85!w<F!~PG9!~P&7!~P97!~PJ6!~P?6!~P];!~P[7!yy;8!yy;8!yy<8!yy;8!yy;8!yy;8!yy;8!yy;8!yy;8!yy;8!yy;8!yy;8!yy88!yyG!sm/9!vy;9!vy<9!vy;9!vy;9!vy;9!vy;9!vy;9!vy;9!vy;9!vy;9!vy;9!vy89!vyD!}rG!%nS%4!%nS84!%nSI4!%nS>4!%nS\4!%nSZ4;!y^;!%iv;4!%iv:4!%iv:4!%iv:4!%iv:4!%iv:4!%iv:4!%iv:4!%iv:4!%iv:4!%iv74!%ivD!sk0!%d~;4!%d~:4!%d~:4!%d~:4!%d~:4!%d~:4!%d~:4!%d~:4!%d~:4!%d~:4!%d~74!%d~B!}<G!%d^%4!%d^84!%d^I4!%d^>4!%d^\4!%d^Z4?!yC<!%`-:4!%`-:4!%`-:4!%`-:4!%`-:4!%`-:4!%`-:4!%`-:4!%`-:4!%`-74!%`-B!si0!%[5:4!%[5:4!%[5:4!%[5:4!%[5:4!%[5:4!%[5:4!%[5:4!%[5:4!%[574!%[5@!|]G!%Zm%4!%Zm84!%ZmI4!%Zm>4!%Zm\4!%ZmZ4C!y#;!%V<:4!%V<:4!%V<:4!%V<:4!%V<:4!%V<:4!%V<:4!%V<:4!%V<74!%V<@!sg0!%QC:4!%QC:4!%QC:4!%QC:4!%QC:4!%QC:4!%QC:4!%QC:4!%QC74!%QC>!{~G!%P{%4!%P{84!%P{I4!%P{>4!%P{\4!%P{Z4G!xd;!%LJ:4!%LJ:4!%LJ:4!%LJ:4!%LJ:4!%LJ:4!%LJ:4!%LJ74!%LJ>!se0!%GQ:4!%GQ:4!%GQ:4!%GQ:4!%GQ:4!%GQ:4!%GQ:4!%GQ74!%GQ<!{HG!%G1%4!%G184!%G1I4!%G1>4!%G1\4!%G1Z4K!xI;!%BX:4!%BX:4!%BX:4!%BX:4!%BX:4!%BX:4!%BX74!%BX<!sc0!%=_:4!%=_:4!%=_:4!%=_:4!%=_:4!%=_:4!%=_74!%=_:!zjG!%=?%4!%=?84!%=?I4!%=?>4!%=?\4!%=?Z4O!x-;!%8f:4!%8f:4!%8f:4!%8f:4!%8f:4!%8f74!%8f:!sa0!%3m:4!%3m:4!%3m:4!%3m:4!%3m:4!%3m74!%3m8!z4G!%3M%4!%3M84!%3MI4!%3M>4!%3M\4!%3MZ4S!wk;!%-t:4!%-t:4!%-t:4!%-t:4!%-t74!%-t8!s_0!%%{:4!%%{:4!%%{:4!%%{:4!%%{74!%%{6!yVG!%%[%4!%%[84!%%[I4!%%[>4!%%[\4!%%[Z4W!wP;!$}&:4!$}&:4!$}&:4!$}&74!$}&6!s]0!$x1:4!$x1:4!$x1:4!$x174!$x14!xxG!$wi%4!$wi84!$wiI4!$wi>4!$wi\4!$wiZ4[!w5;!$s8:4!$s8:4!$s874!$s84!s[0!$n?:4!$n?:4!$n?74!$n?2!xBG!$mw%4!$mw84!$mwI4!$mw>4!$mw\4!$mwZ4_!vr;!$iF:4!$iF74!$iF2!sY0!$dM:4!$dM74!$dM0!wdG!$d,%4!$d,84!$d,I4!$d,>4!$d,\4!$d,Z4c!vW;!$_T74!$_T0!sW0!$Z[74!$Z[-!w-G!$Z;%4!$Z;84!$Z;I4!$Z;>4!$Z;\4!$Z;Z4g!v<8!$Ub-g01lAp!+%R%g01mTp!+B,R!+AR'HO<O!-/W%g01nhS5wp,1S!&yS%xQ1sO3g01o!+hT$p,3HWF!x=%1r!&lc%4uO1S5yO1S5z!+e8-Q1r!s5,!&ph2!&r6%!,7T$1O1S5{!s,%|!&l~$}O2g020W!tE;3O!-1P-2Q1u!s5,!+E],9O1S5~O2S6!wD$g021f!sy8sQ3j!sm%3j!sf-:O1S61O2S62!sf&34!w3^Q3=!,Yp'1Og024KS63g024gS64g025RS65!sL-!ta%1s!uj'O2S66g025jS67g026OS68Q2AQ65Q3fQ1ug026nS69Q3=Q1sg027PS6:Q2A!&{\$6;!tN,!vd&!sD&!t-,<O<Q2wg027jS6=O1g028VS6>Q!s3&96S6?Q2A!s3%TS6@!s3':2S6Ag02:VS6B!s;';AS6Cg02;`S6DQ6Dg02<@S6Eg02<`S6F!z8$2=KS6G!tu,Hg02=nS6IQ!s<&!tm,JO4g02>US6KO7g02?5Q!t;&Q6EO2S6Lg02?Wf0f2!uR$tg02@IS6MO2S6N!{Q$!s9$if0f2O2Q6MO3dg02AU!tM%f1O3O4S6Oi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q66f0i287__arith!s<$8O4i297liafas!sO%9Q1OQ63Q64!w{$!,_n&<Q4kO1S6P!xa&!{J'kO2S6QQ67Q!xW1Q69!x95<Q6PQ2k!xB&2kO2!x:$!x$$Q!x0&Q!x'&Q!w~&Q6A!v_,CQ!wj$Q6EQ!w`$Q6JQ!wK+!sv$4Q6KO7Q6LQ6O!v8%!v+%!u{'Qf0!up'!ue%O@g02B4g02C;S6Rg02CWS6S!'?@$O2S6TQ3=g02D7Q43!|^%2sp!|c1O6S6Ug02EJS6V!'?z%1sQ1sO4S6WO4Q6RQ6T!v-+6UQ6WO4O2!#8v$!-j#,p+050!#8<-1Jp+051!-Qm+52O1S6X!-Qe$6YO!-W|-!s]>4yO1S6Z!s]&!-VX&mO1S6\!s_>v!sW&]!sW%5_O1S6^!sW72!sI'bO1S6_!sI8!-Uv%5fO1S6`!sI8lO2Q2m!uAA}O1S6!-Vr%6!sz'PO1S6c!s_@3RO1S6d!s_&e!uz&cO1S6f!t[8q!t&&vO1S6g!w]A4O1S6h!t&&i!s_&jO1S6j!s_=5~!sW&k!sW&!wW$l!sW=3z!sW&m!sW&pO1S6nO3!tf9Y!sT&o!sT%4qO1S6p!-S$&!s$3!#@dE5!'L0%5!'L085!'L0I50!#@d=5!'L0\5!'L0R!vT/3Q!|]B4Q!|G$!|?74Q!|1$!|%74!|%%!{y74!{y%!{q74!{q=4Q!{[$!{S74Q!{=$!{574!{5%!{,74Q!zo$!zg74Q!zY$!zQ74Q!zC$!z;44Q!z,$!y}>!so25!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu=5!vu:5!vuA!}rG7!}r&5!}r95!}rJ4!}r?4!}r]9!}r^7!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ=8!yZ:8!yZB!sm29!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX=9!vX:9!vX?!}2G;!}2&9!}299!}2J8!}2?8!}2]=!}2^;!y==<!y==<!y==<!y==<!y==<!y==<!y==<!y==<!y==<!y=:<!y=@!sk2=!v;==!v;==!v;==!v;==!v;==!v;==!v;==!v;==!v;:=!v;=!|PG?!|P&=!|P9=!|PJ<!|P?<!|P]A!|P^?!xx=@!xx=@!xx=@!xx=@!xx=@!xx=@!xx=@!xx=@!xx:@!xx>!si2A!uv=A!uv=A!uv=A!uv=A!uv=A!uv=A!uv=A!uv:A!uv;!{nGC!{n&A!{n9A!{nJ@!{n?@!{n]E!{n^C!x[=D!x[=D!x[=D!x[=D!x[=D!x[=D!x[=D!x[:D!x[<!sg2E!uY=E!uY=E!uY=E!uY=E!uY=E!uY=E!uY:E!uY9!{4GG!{4&E!{49E!{4JD!{4?D!{4]I!{4^G!x>=H!x>=H!x>=H!x>=H!x>=H!x>=H!x>:H!x>:!se2I!u<=I!u<=I!u<=I!u<=I!u<=I!u<:I!u<7!zRGK!zR&I!zR9I!zRJH!zR?H!zR]M!zR^K!wy=L!wy=L!wy=L!wy=L!wy=L!wy:L!wy8!sc2M!tw=M!tw=M!tw=M!tw=M!tw:M!tw5!ypGO!yp&M!yp9M!ypJL!yp?L!yp]Q!yp^O!w\=P!w\=P!w\=P!w\=P!w\:P!w\6!sa2Q!tZ=Q!tZ=Q!tZ=Q!tZ:Q!tZ3!y6GS!y6&Q!y69Q!y6JP!y6?P!y6]U!y6^S!w?=T!w?=T!w?=T!w?:T!w?4!s_2U!t==U!t==U!t=:U!t=1!xTGW!xT&U!xT9U!xTJT!xT?T!xT]Y!xT^W!vz=X!vz=X!vz:X!vz2!s]2Y!sx=Y!sx:Y!sx/!wrG!,-x%5!,-x85!,-xI5!,-x>5!,-x\5]!wr^[!v]=\!v]:\!v]0!s[2]!s[:]!s[,!w8G!+~<%5!+~<85!+~<I5!+~<>5!+~<\5a!w8^_!v@:`!v@,g02Ej!sR$!$6y'+05^p+05A!$;v,5_Q2fQ4kQ1}!sF$!,{_$2GD!su$!sa/_p+05B!sa/`Q1mQ4!+V:+!s`$H!v6$a!s`/`p+05C!s`/aQ1WQ4gQ1t!sF$!sa&J0!tT&aO1!$2Z%2A!$1L2g02KAS6qQ2Af1O2S6rQ!$6V+K_S6s!$1[6g02LCS6t!$1w8!$26=g02LgS6u!s1%MJS6vQ2A!$6k&YO2S6wQ10Q1yO1O3S6xO2g02MmS6yg02NTS6z!sP$3O2S6{!$2s'!$3P?{Q6IQ6x!sS&O7Q37Q6DO1Q!u6VQ!u1$Q!u+&!ty%`!ty%|O2Q6yQ!tdQ|!td+O8!$52:i2:4__x1!z{$!$;{$!$>z$|f0O2Q1uf0!/nc%!s?'xQ3N!,@U$Q1uf1!,y{%!|%-:f!y2'cO1p+05[O2!$6<$i2;;!$9+%_de!$9h$;!#3Z'!w|$O7S6}Q5UQ5w!yw/XQ1YQ5UO2S6~O2S7!tj$!sE'!~O+2AQ5wQ70Q6!$@e$P?S71!sN-!sP'rQ1sQ!sj%u!sU$~!}z'!so,!tT2bO1!sM$S72!tI+b!tI52!tI$Q!tD+b!tD42!tD&2!tD+!#5vF!+tw%5!+tw85!+twI5!+tw>5!+tw\5i!#5vT!w%5d!w%&!v~+d!v~4!sR+e!wU+3!w82e!w843!w8&3!w8,!sz8f!sz+4!sz2f!sz44!sz&4!u$'!x2F!+nx%5!+nx85!+nxI5!+nx>5!+nx\5m!x2X!v_/h!v_&!v\2h!v\3!sW+i!w8+5!vn&5!vn&g02QP!#9i%jO!sp'!-|I$!#<3%QQ3K!sH-!s{+j!y]+O1Q1Qg02RaS76!sT1!sv-!tl%g02T!z6'kO1!+[n$!x[&1!s>/S77!tz&7Q!$MV'UH!v&3l!uQ+8!sM$S79Q2A!#5='UdS7:!sT,m!sT+;Q5YO2f0O3i2<1z!w6$<g02VBS7<Q2AQ!sn-f0Q5wQ7;!tV%3!sR%!$GM%79O2Q7:Q78g02V`Q61O1!ty$W>Q78Q6!#=K'!$Gn_HQ6y!#<N%61!$GnD!vn%61O2S7=!$Gy&!$Gw%3O6!w0,l!w0%>f3O6!z#&!uB$!v;$Q7>!wv$Wa!#@0%n!#AM/m!x{/m!#93'28Q2aQ3f!$KX$7?O!w[$@O2S7Af>!vT'AO2O8Q2DQ6>!/[\$7BQ7B!|z'?Q7BO1S7Cg02XkS7D!tO&o!}7$fO1Q4kO4g02YkS7EQ7Bf0O2S7F!#D$$!xg$ZMS7Gf0!tr/n!zo'3O2i2=2bs!x8$=!wu$[J!sL-1s!s:%lS7H!0+s$!s@/!v}&!s;+!sR$\PS7I!sO2O3Q!s:+o!sc'2tQ!s{-60!s{660!}6$!#5AD6!,{}%6!,{}86!,{}AtQ2Af2!tE$!-@;,!y3'6!,{v$2n010!s#$20000!#5i6!~S-63O!se/2!#5}[6!,|aP1!vp,1!x/,\mS7Jg02]NS7Kg02^VS7!+f8%63g02_\S7Mp+065g02``S7NQ2AQ2vQ2A!$]^$vQ2AQ4q!s9'!,{^%!s=%!yn'62!#3['O!sA&!v%%!+fv%2AO1O3S7P!/y,&g02a=S7Q!s0$bDS7Rg02cGS7SO4S7TO3S7Ug02dKS7Vg02eSS7W!+fq6!s%X6PO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7!~X$lO1S7mO1S7nO1S7oO1S7pQ5UQ4kg02f[S7qQ7WQ!sD%rg02gcS7sQ2eO1O2S7tO4S7uQ2vQ7KQ!v#$hkS7vQ7tQ1ZO2S7wQ1c!uK$=O1Q7s!0&h$4S7x!sZ%g02j3S7yQ6Mg02k;!sI'!sQ/z!t,+Q7rQ2eQ4kQ!w2+!u$%{O1S7|O1S7}O4S7~!sX'!s~'mS80g02l_Q5UQ7}O2S8!t1/82!t1-vQ7qQ7r!sE$V!u\$83!uC%84!uC985!t>,2zg02mg!u>686!u>01VQ4g!u>&!u1$87O1S88O4S89Q2wQ7K!zP$8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@g02nYS8A!|?'!%ib'Q2f!-6U$!#;p$2f!#;p'Q2ff0!#;h'!#Qe:Q!#QV+!#PvBogS8BQ!#N%%!$\6$eO2S8CO3S8Dg030JS8EQ8D!#;YA!#N5,!tv$1Rf0!sq&FQ8FO3!#Mh&!$Pm$!#;x,;Q5wQ2fQ7@O2g0311S8G!s6%!uVI!#T%7!#QlXH!#QQ/S8H!sVA!vW23TO2S8IO3S8J!so$!#Qm&S8K!#SVb!th$!wK+S8L!thBDQ6I!#T-,!z=$M!#SLE!#SD3sf0O2S8N!s3$Rf0!u\&O!-Sb$8PO!$kj,1Rf1!xb&QO2S8RQ1uQ8Q!#FC%!#S_0p,1Sp+04I!#SY&!#SJ%3O6O8S8SQ2DQ!#@A-7CQ!#@4&64Q1QQ1Rg031TS8TQ!#9Y$6Q!#9TX3!#9T&8U!#9T/3!#9T/8V!#9T&Q7QO3Q7RQ7SO4S8WQ7pO2Q5!+y}$4kO4Q!#A^+Q!#AY%8TQ8WQ7t!#AR$!#AL&eQ!#;s+Q7TQ7uO4eQ7JQ7KQ7UQ7xQ8?g032XS8X!sN'!uO$3T!#3$$3F!|1%p-0!|4p8Hg033mS8Y!sE7f3O6S8ZO7S8[!{<+8H!ykCi2>4__p!#Z?$>S8\!u+&1qQ8Nf1O2S8]!z1&!s3$^!yG/!s+$>S8_f0Q3V!yS,3!yS/S8`!#J'jIQ8I!#I{C!,t,$TO2!#Ix0S8a!w]+!s%%!wc$!#b3534QS8b!}g$!s+$!tu&f2!s6'qQ2Af2O2S8cf2!sE'O4O4f!uJ+O4S8d!xVBg034o!xoP!xg94O6S8e!#4%AJ!#Ma+1cO2S8f!#b2+!t=Q5O6S8g!t=H!#bH,3}O!,+5$!#5B%!#6x,!#8ym!$uN'2!s%O!+qbQ!$|d$!s$_S8hO2S8iQ6yg035SS8j!u5$!#gF$TO2!u@&43O2S8k!vV+S8l!w\;6O6S8mO7S8n!vx,!wiQ4z!wi/8!#3@D?4__x!#66$?!#3F$i2@4__p!s:%@i2A4__p!#AN$A!}-2g0366Q1qf2Q1rQ8O!zU$O2Q1qf3!s8&4!#Li%!#:j%8hQ3Kf2!v4$O2S8of5!#PO%Rf2!~P$!%#k+!uB$!#:}-!#4b0?!#4h$!s+$@!s+$Af0Q41Q1rQ3|p,1SO2Q3Q!$vT&Sp+03ep+03mO7!#520p!#AEH!{3W{!#?D1q!#?DF8J!~6-!#?4Gf0Q8FO2S8rQ1uQ8FQ8O!vX&!#DH9O:S8s!#>HE!#<N&wO2!xK%!/^@'!#<|>!#IU%2O3S8t!#=+=x!#=+0zQ8>Q6;!sy&8T!sJ$!sr'S8uQ8uO3eS8v!sn3z!sn1~Q8=f4!uTNrO2S8wQ2e!#?PE}!#?PA~!tZ082Q8<!#?10!s%%vQ6=g036PS8xg037<S8y!|`%7eS8zQ2AQ4fO2S8{Q!s?$Q!s:%3AO2S8|!s4'=O2S8}!#TH$38NS8~O2!{&'O3!{++!#;P63!#;P/3O2S90f3!#;P-S91f1Q8cO4S92!#@~C!{m@!#5k$!0g:%2S93Q6IQ6H!#>F&!#9=B!|qB8EQ9!#6]'94!#:4Y8lQ8gO7S95!#6{H!#v@%H!#6k,!#6mB!#6e$i2B4__x!#6Q$B!#6s$!y301uf!#_@&IQ2Af1f2O3S96!#6B/4!#6B%f5O2S97Q1uf3!s[$!#6,1!#636B!#69$f0Q41!,<e%}!{}$O1!#q$1!s9%~O2S98O2f2f?!#6@%S99!#3V-Q1u!}g&81O2Q8u!|$582!|$15Q8;Q!#HM41W!#HM$8`Q8aQ!#7B~!#7B$B!s2'!#?^$VO2S9:O3S9;!yh+<!soA9;!#7[[1Rf0!tB&=O2S9>Q1uQ9=!#7eF9?!#57L84!#7e;!#7F>85!wx16Q8:Q!#6|386!sL1!#ZF'Q!#Yv,!$+N,62O1!s0,fA!#Z%%!#bW,!#X8'!#P<&!#Z7m!#36%!$%\,!wr?S9@!t]+f0!tU%1!s>$Af0!tn&4O1!#Yl4!u`-!#mq1gO1S9BO2O2S9CO2Q8G!sS-9C!#Z8u!#YcB!#4w%!$,%-_!#Dt,S9D!#YZD!t2V:!#Jk0!#Y/H8N!$,F%wO2S9!-`H%8^!#61$!#vj$!$,=2!wk'!#rJ$!#Xb69F!|YHw!}`$O1Q4g!#>_=88!#>_@89O4eg039:S9G!|B%O2O6!s$1g039[S9H!s_/!#dV%uQ8@O3O4S9IeQ9Ig03:bS9!}4%!t7'4Q8WO3!sX&89!s/'!#eB&!#eq'!#fa+!#gC'!#g~'x!t?,!#eN'!0fq%9K!s1,Lf0O4Q!tx+4Q8WQ9LO4S9MeQ9Mg03<0S9NQ!$:5,67Q6YO2S9O!%5&<6!%&W$S9PQ6\O3S9Q!sG6]O2S9RQ6^O3S9S!sG52!sG$TQ6_O3S9U!sG6bO2S9VQ6`O3S9W!sG6lO2S9XQ2mO3S9Y!tR6!sh$ZQ6cO3S9[!sG6eO2S9\Q6fO3S9]!t16qO2S9^Q6gO3S9_!sh6iO2S9`Q6jO3S9a!sG6kO2S9bQ6lO3S9c!sG6mO2S9dQ6nO3S9e!sG6oO2S9fQ6pO3S9g!sG5!%=M%NQ1OO3O2S9h!0nK$9i!uG6TO2S9jQ1!ss$kQ6!sW$!vg$!tV$nO2S9!t?$pO2S9!uu$rO2S9sO2S9tO2S9uO2S9vO2S9!~E$xO2fsQ9NQ9QQ9xfo!s1$SQ9wfk!s1$UQ9vfg!s1$WQ9ufc!s1$YQ9tf_!s1$[Q9sf[!s1$]Q9rfW!s1$_Q9qfS!s1$aQ9pfO!s1$cQ9ofK!s1$eQ9nfG!s1$gQ9mfF!s1$iQ9l!#}h$9NQ!uV$!$#G$1OO4!s$?S9y!vK,!{b$Q!#e8'7!#e8P98!#d~/4!#d~/9z!#d~89{Q7r!$2729P!tV&9{!#r@,l!#Ht$|!sT4R!sT65^!sT%!/bJ39T!sT7!,RQ$9~!sT4V!sT7!#vP$:0!sT4X!sT,83!sD4Z!sr7O!sr%1!sT4\!sT-s!%HG$:2!sL4^!sz7h!sz%!tP5`!sT7c!sT%!%:G39b!sT7k!sT%5!sT4d!sT7o!sT%!&a^39f!sT-p!sD4h!sr084Q:2O2S:7!sO4j!tC1vQ9|!#xO$:8!sZ&9!sZ&6!$t>1!s$3S::eQ::eg03<KS:;Q9{!#3@%vQ6S!#Rc$=SS:<O2S:=Q!%Qo$:<Q6XQ7rO4Q2vQ!s=0ZQ9|!s=51vQ9}!s=6!%UI%9~!sB52aQ:0!s=6kQ83!tF6aQ:1!s=6dQ:2!sk6pQ:!sk7hQ:4!s=55~Q:5!s=53zQ:6!uJ6YQ7p!s=6NQ:7!s=6gQ:9O4Q2wQ:=O!0}j,!s$7S:>O3S:?eQ:?Q9NQ1qQ3QQ1up!,Tc5!s%~!s%L5|!#f6C:@!sIC!s$CS:AO1S:BO2S:CO2S:D!|6$!#wS&4qO2S:EQ1uQ4qQ!sM%FO2S:G!sM&3y!v`$!/,A&NO2S:HO2S:I!sn0!#T2'5O!#T2%:JO2S:KQ1uQ:J!wE&:A!ta%LO2S:MO2S:N!sl0!#8q$5!~|%OQ1u!s8,Q1LQ:@O1S:PO2S:QO2S:R!#=F$:SO2S:TO2S:UO2Q9NQ3QQ:!#Kd&8\Q!#s61L!#s60!#v;yZQ8KO7S:V!#Z@OG!{_$!wM$W!#LB&:X!#ZJG!#Z6&1qf1Q8!vD$Y!#K2$:B!#K00!#YH'3Q!v2:O4S:ZQ9NQ:GQ:U!s/$EQ:!#y^y!#h4@k!$U?08ZO7S:[!vsJ!$%g$jQ!#Y,-4pO2O3S:\!#^K'!v{PQ1rQ43f0O!-q,$:!#zL%Q3Kf1!t&$S:^!w5;O!%b~&4P!zB~!zB/!#\DE!$Xf,S:_!vwI:\Q6IQ!za+!z^U1rf0!/Sv&:`Q1uQ:^!zf=!w9$!vZ$O2S:a!vd;O4S:b!zk$IQ:T!~g$yQ:H!~g3{!%qu'+041!wO~!wOS!$2^$z!$JW'!#Wq-!#3BJ1N!se,!w\ZzO!$Z3$f1!st$!{19y!vc>O4S:c!wN$NQ:S!s/$KQ:M!$%E-Q2!$%B6Q!$$RC!#Zr=8e!#kdD!#jN,8HO8S:d!#i}H!vI&B012@!u70!$-5$!#y&%8of4O2S:e!$-?%!{C$f!#xaF!#x[%u!#<6+7O!#<6&g!s-$!#iq$:gf=p+040O6!zt8!vxwe!z;G!$8e'S:h!wMP!#;[LL!{?-!w|df!$fJ%!$]E%:eQ1uf2!t3$!wvNrQ1sQ:g!wdBO4S:i!{l$RQ63!s/$OQ:Q!#4E1!#@{'7O1Q1wO2!s5,p+060!#4V~!#4V,!#do0!wcLP!#3|]!#dI$uf1!sm$!#8O:!#DM'!1[:%!v;>O4Q1OO4S:j!#Wv&!#E<-g03>[S:k!#Wu%8!#WuP:JQ!#Wu-5!#Wu/:lO!#Wu7:mQ7nO2S:n!u`$Q:nQ:BO!$,@&!#F|&:kQ:mQ7oO2S:o!sO&o!sO>{O2S:p!sO&p!#8H$!sO8|O2S:q!sO&q!|X%!sO787O2S:r!sO&r!xD%2!#S&/S:seQ:seg03?_S:tQ:mQ!#Ri$68Q2AO2S:uQ6V!&$V%7!u^$4S:vQ2vQ!s@0o!s@&w!s@4{Q1NO4S:x!s@4|Q:LO4S:y!s@387Q:PO4S:zQ2wQ:uO1S:{!#P#-!ux$}eQ:}!|G%eQ63eS:~g03@hS;0!xz&9!$D'Y6O!#7S%;1!y406!y40;2!y48Q:{O2S;3eQ;3Q9Ng03B1S;4!#hs%8!ti&:!zeRg!tW07!tW15!ze9;6Q6Vg03C9S;7Q2tg03D?S;8Q!$Ug$5tO3S;9Q2zO4S;:O4S;;Q1qQ!tz-!sh$Q!sc$Q;8Q!$US$1!-,5$!1iM$;<O3S;=!sk&>O4S;?!skBrQ2eQ5kO3S;@!s^&AO4S;B!s^A!$T[$!t>%C!s^&DO4S;E!#PE$;FO2S;G!#P@$!#Q|%VO2Q1rQ5u!x=&H!#6fa!#KoQBQ!#H&%G!yu$UO2O3S;I!#6XV!#K^'1RQ:^!sr%!#K\CRO3S;J!#9^m!#JnJ!up3tO2O3!v1$M!usX`!us$!up%tO!$yR$!us8!#Jk,R!$I}1;K!#9-%!ve'8TQ;6Q7pO2S;L!vp&!t6&;L!t6,O2eg03EES;MQ;6Q;9O2eQ2tp-0g03FJS;N!zb':O3g03FgS;O!{'-g03GkS;P!sL-S;QO4Q!sv&Q!$fj/101eQ;;eQ9NQ;?Q;G!{4,2hO2S;R!tq&2gQ;<!tq&S;Sg03HHQ3hO1S;T!sW&3iO2S;Ug03HmS;VQ1W!-9z$;W!u{'WO!$ix'!s?$X!s4'\!#An0S;Yg03I^S;ZQ1Y!#eR$;[!$LZ%1YO2S;\!sa'Z!#9f$!sz+!-jk/S;^!sN'!s\$_Q63g03JFS;`!t$%f1O3pB0000i2C2Ha!xw$CS;aQ!sS$Q;!//J+!s>$bg03JjS;cp!&FA';dQ!0,W%s!s7$!~l'xO2S;e!t]1fQ!uI%3MO2S;gQ!u>+3M!u>+3N!v+3h!t['!u'$3M!u',!t}'i!sH&!ss&!#N60CS;j!tF&61O2S;kQ;\Q7=!t>&62O2S;l!tA1m!tA061!tA5n!tA0!sk%o!tD1p!ud'!yK$q!ud-~!ud+40!ud3r!ud1~!tI5s!tI0!sh0!sF$t!tF&1zO2S;u!tF,1z!yD,{!tF3v!tF01z!tF5w!tF0!sh0!sF$xQ;VQ!1{=&;y!sN'mO2S;zQ!{U,n!tI3{Q;c!#>N+E!#>N'|!vv&}!s`&;|O2Q;o!yx'!${h+6G!sZ+~!$+K2000S<0Q;c!sQ&F!sQ'<!#KJ&!s>+!z{+!sF%!{1+!t4'H!sa&!t+33!w7&5UO2S<4!w7,5U!w7+!sy%5!s_16!w:05U!w:4<7!sH&<!w21<8!tA'!s}$9!tA-!yr,6!yr3<:!t>1!yr5<;!{=1!yr3<<!yr'vO2S<=!yr-v!yr,w!tF3>!yr1v!tF5?!yr1w!tF3@Q;VQ!-IM&<A!uc'PO2!yo,5Q!tF3BQ;VQ!1qJ%!sK&2fO2S<C!s\,2g!s\1!$[x3!#Uh8!$GO54!s<'cf4!$[o1!sU?!s6,!$H0$4O2S<DO4S<EO4!sL+90!s{1O4!#Q]C!$GJV!#B%,!$HZ%!vN$FQ8CO3S<G!#gp&!$HW_H!$W32!$Ig&1O3S<!$Ic38HO8S<IO8!$H~Y!t[G!ub$52!%,M+8m!$]L[!$ZV<7O6S<J!$^My!u?$<F!#\9&<K!tT;8O6S<L!#WPK!y%/{Q8fO3S<!#]G'<N!$L=$!#\BMBi2D4__x4!s4$D!#ER%B012@!s+$A!}89!~x&Rf2!$T,$!~W$!#aW&S<O!s/%!#EJ'!|U%P!$[|$!$L|,3!$\@&<Qf7!sB+1sf5O2f9!#C$+Rf4!$];%!~{0!s+1!#]u0!$MC$D!#GE$!s+$!$\\+3V!#c&2PO!#9~&R!s-$Q<Rp!&SK&Q2gf1fVp+04Ip+04eO;!#H+$i2E8__sat25!$]1$Ei2F!s8'!#HJ$Fi2G!s8'!$N8$Gi2H!s8&6!$jD$Hi2I!s8'!$Eh$Ii2J!s8'!$A0$Ji2K!s8'!#IR$Ki2L!s8'!&Vy$LS<Si2M!s;'!xf%Mi2N!s8'!xr%Ni2O!s8'!u,%Oi2P!s8'!u,%Pi2Q!s8'!u,%Qi2R!s8&7!u,%Ri2S!s8'!u,%Si2T!s8'!u,%Ti2U!s8'!u,%Ui2V!s8'!u,%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\4cstr!s4$\g03K[S<T!#9z&S<U!0Pb%2AQ1[Q1sO3S<VO1S<W!s<&2fQ1RQ28Q1[Q2gO2!$}0%!sd%X!%2L+S<Yg03L<S<Z!sF,[Q;]!#N4+<X!#=%$<X!sE$!{0'S<\g03LcS<]!s`,^Q1u!t`&2S<!$?C$!s7$!sk%r!sk$s!sk/`g03MJS<a!sk,bQ<V!u='g!uS$!sS'cg03N0S<d!sS,e!sS,<XQ2f!sS,fQ2g!s='AQ<T!|?&>!|?+g!vc,6~!vc&hO1S<i!vy'!sW$?O1!vj&6~Q1S!s<-!#i/%!}B+!s:'S<j!w$/kQ<Z!sH4lQ<5!w&,!si+@!sG+m!w<&m!#DZ/S<nQ<]!sS4oQ1u!u;&2S<p!w>&6~!t#,A!sR+q!wP&q!wP2rQ<a!sS4sQ<h!v+'!uq'B!sD&!wa0tQ<d!sF2S<u!sd,!tW+C!sD+v!s8,!sn,w!t6,!sP,x!sh0D!s>+y!xH%f!%R|$S<z!x@-!tm%S<{O1!s9%f!x5+2Q1S!$N}'Q5w!s2+!tU,|Q<Z!s=&S<}Q;l!wr/f!%J,$S<!#GK%<!#JL0S=0Q<]!sK'=1!wQ$2!$_G%!w_%!tD$!%OM$S=!#Wi%=2!wW1=3Q<a!sK+4Q<{!wO+f!%O4%!wG-=5Q<d!s>&S=6!sT,5wf5!s<$f5!sS,7Q1S!s=&S=8!sM&6!s6&9!vt%!#TJ+=:!vv,2a!vv%=;!vv'!$7A$R!$Vq%1S!s^-<O2Q5x!vv-==Q<Z!sG->!#Ib%!s4%!#bc$eQ1uQ5x!s:$!v',@Q<]!s_-AQ1u!tZ&!vs'2a!t:$Q1rQ!&uf$!sd-BQ<a!sd-CQ=!$ld&=<!vd0DQ<d!sO-E!sO,5xp,1S!sP,FQ=<!s>%Q2Af5Q6:g03NVS=Gg03O<S=H!uO'O2Q=?eO1S=IQ!$VQ,!sA%S=Jf=Q6:Q=GQ!sY%!zU&;l!sY$K!#?A+8!z+$f!%N;$O2S=LfE!s`1!#4>$<5!s`$M!s`,@!s`%@!sH&S=NfM!s`0!#8#$Q;]eS=OO1S=P!sc,H!sc%H!sK&S=Q!#{16!$my%Q8x!$mV&!$m_%g03O]S=R!s1%PF!s-&g!$kb&=SQ8|O3S=T!$n70!&vV&S=Ug03QES=V!sa%QnS=W!zI%O2S=XQ8}O3S=Y!#jl%!$nQ0S=Z!$nTH!s6<90!#M>$!#N='!sQ38c!$o,-S=[O4S=\O4S=]!$6Kv!#K0-4yO2S=^!#Gl&=_!$mh$=`!#J8C!s=8g03RWS=a!tcU<HQ8E!$nZ,6S=b!#J6H<GQ8E!#J6$g03S;S=c!sw&6{O3S=dQ=^O3S=e!#hR+!#MeYm!#iuF<FQ8I!#im$!%=K+=f!#LTJ!$lL1;<!#jb3S=gO8S=h!#LZP!#LL/!}-21qQ:ff3O2S=iQ<Vg03S^S=j!#4V&k!#9+&Rf3Q2eO2!#DG'f2O2f4O2S=l!#5,&Q1qf6!~V$Rf3!%%U$!$8/$!s:+!#i6'!t-'m!s/%!s++!#L;6!$'8+3QQ1ufK!#CC$=n!22X%Lf2fQp+04nO8S=o!u|$!#lq%i2]2H!#I-$]i2^2H!vH%^i2_3H1!s?%_i2`3H1!s@%`i2a2r!#I<$ai2b2q!s2%bi2c3H1!s}%ci2d3H1!#H`$di2e3H1!wC%e!sk'f3H1!#I^$fi2g2r!#JH$gi2h2q!s2%hi2i3H1!#J=$ii2j3H1!t:%ji2k3H1!sM%k!tr'l2H!#IU$li2m2r!u2%mi2n2q!s2%ni2o2H!tp%oi2p2H!to%pi2q2H!tn%q!s+$^i2r2H!tm%!#JC$0i2s1!sC%si2t2H!te%ti2u2H!td%ui2v2H!tc%v!s+$]i2w1H!s1$wS=p!#pz8wO2S=q!%09'rQ1RQ=q!xw,O2e!#o}&=!#pu'Q!#pp+>O3S=rQ!#pn/Q!#pi+!sE$s!#pi'=s!#pi5?!#pi$BQ;FQ9NQ<CQ1rQ5!#G@$S=t!#uwa!%@J-L!#u:O8]Q8R!{`4>!$Kp/NO3S=u!si$!#wviV!#4:W5k!#wvaY!~b&1!sq$!~b-!uq3Q!uq-!un/S=v!yx9rO2S=!%/5%!yx+w!t5,!yx-@!yx7AO3!yu<AO3S=x!yu,x!yu6B!yu%EQ!$8$$!tm&dO2S=!#n=$RQ1\!#w`,=zQ;TQ;UQ;WQ;YQ;[Q;^Q;aQ;bQ;dQ;fQ;gQ;hQ;iQ;jQ;kQ;mQ;nQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;{Q;}Q<0Q<1Q<3Q<4Q<6Q<7Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q<@Q<AQ<B!#Bd3!#h07=\f1Q91O4S={!#fo~Q!#<1$9:O3S=|!#eX2!#eSF!$?=-!#=vO<K!#eC0!#b1$S=}!#<Vk!#ap+1V!#H7$!#ad&:eQ1qQ<Pf6O2S=~!sQ,3!#a35S>!#;sKVQ41!#`\+1\fFp+04Hp+04dO8!|j-E!s+$F!s+$G!s+$!#7|$I!s+$!$+|$KS>!#8J$L!s+$M!s+$N!s+$!v:%P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$\Q<T!$$@'>2Q!#\}'1W!#\}+1\!#Y&%!sN'3!#P/,>4Q<Z!sA,5!#\x/>!%{=%>3!#\x0>6Q<]!s[,7Q!#\h-!s[%r!s[$!#Oz->8Q<a!s[,9!#\6+1\!#Oy->:Q<d!sN,;!sN,>3Q1W!sN,<Q1\!s=&2AQ<gQ<kQ<lQ<nQ<oQ<rQ<sQ<tQ<uQ<wQ!#Wx$!#Wf%zQ<|Q<}Q=0Q=1Q=3Q=4Q=5Q=6Q=7Q!#TL$!#TB$=:Q==Q=>Q=@Q=AQ=BQ=CQ=DQ=EQ!#QE0Q=IQ=JQ=KQ=LQ=MQ=NQ=PQ!#Nw;!#N}+g03T;S>=!#NI/4hO2S>>!s:1gO2S>?!s:&=R!s+$SQ8{O3S>@Q8|!#NL&!#Ou&=Y!sR4!so%iO2S>AO3!sE&>@!t6'|Q=V!sQ$XQ=UO3S>BO3O3S>C!#OM'!%>zC!#OX65Q90O4f5!#Nq+f5!sI4!s63<D!#Ok1!t-6qQ2Af5O2S>D!t+2!s2;!#PN'5!#w9g!#NwV!%fg%aO2S>E!#O&2>F!#O&IF!#O&'Q!#N}$>E!%Az,9O1O2S>GO3!s;'!xb$H!%O^,!#8BY=_Q!#u^G!vN:!#QYI=|Q8EQ!#Q8N!st?>!#S10!#;4ZLQ!#QL/=g!#v?&!#;5SDi2x4__x5!s4$x!#;I>!s%%=;Q!#Pm'>I!#e3%!#Pe&2af5O2f!#7z,Q=~Q!#Q<-4Q1V!#Q<-3O2f6!sU-!sv%5Q1sO3Q1qf:!#EN%5!#QF55!#QF2!s+>!#vd<x!#Q[4=nf7fKf6!#QU%<!#QW%1a!#Q\$<!vp$!#FV%!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!sJ-!'Q0$g!s+$!'P]$i!s+$j!s+$k!sz-l!s+$m!s+$n!s+$!#S3$!&>v$!#P&%!s+$!#O|%!s+$s!s+$!'QL$!#KP$!#Oe%!s+$wS>J!#Hf784O2S>K!#O`0>K!#O`7C!#Hf6DO3S>L!#Hi;!sE$M!#Hi'>M!#Hi5Ee!%-f,g03TgS>N!su/!$Qo$!sx$O2S>OQ;:Q2vQ>OQ;>!s/'A!s/'DQ2wQ>OO1O3S>!%~c%S>QO4S>ReQ>RQ7JQ6SQ6SQ:<Q2AO2S>SQ68O2S>TQ>TQ6SQ!s7$p-0f0!sM+p-0f1g03V0S>U!&+g%6VQ1=Q68!%<z&!%0G&@!$QTY=O!#oZ%>V!$O{/=!$O{/>W!$O{7f1O2f0O2O1f2O4O2i2y1yi2z1si2{1kn200112y00012112z12{i2|1ai2}1n!sD&|!sD'y12}!~|$|S>XQ6V!v0%Q6V!v'%!$Pv$O4Q4kO4S>Y!wA$T!sN7wQ1cO4!%IV+S>Z!sS=rQ2e!s{+[!sN<84!s{4\!s{?1VO4Q4gO4S>]!y2$TO1S>^O3S>_O3S>`O3S>aO3S>bg03W5S>c!xO&45Q4!%}=&7?g03X@S>d!&62&?O2S>e!$aT%!#U93!#>&$!#=|+!#=7?JQ6yQ>E!#8}&!#8&9!}T$!'\9&a!%nF3>f!tZ'!%QMs!$w@'8kO3S>gQ6yQ!$RM'!#WHF;IQ>E!#W@%!s7$>g!sr&h!#<`&!%QXJQ3Kf0!%i8$>iQ1R!s6&pO2S>j!$AN$>k!#4y+k!$JH%RQ>i!s\&l!#J@%!%Q~%2sp!%R#3>mQ!~ED;!~EZ8!~E+n!~E08!~E1o!$[B8>p!%yx3O2S>qeQ!s&'7JQ>TQ>XQ>ZQ>aQ!{4+1R!#w_&!#LT$r!%qg$>!&9e$KQ1SQ3KQ3U!'ev,>t!sR&uQ>rO2!s@/vQ2h!&00'3f!}D+1S>wg03Y[S>x!|8&>wO2S>y!|8m6J!|8N!u&+!|=3z!#{F&!uY%{!#R$'!#{3,1[!uo%!'pW%!sP%|!#R&-}!#{3&!sB%~!#R'0|!#R'%|!#R'0?0!#{0&!s\$?1!#R+0|!#R+%|!#R+0?2!#{$&!s\%3!#Q],r!#R,-?4!#{$&!sO%5!sO-|!#{$/?6Q>r!s>%Q2AQ<UQ<YQ<[Q<\Q<^Q<`Q<bQ<cQ<eQ!$094!y3'?7!#UZ+>t!vW-u!#UZ$!sN+8!vV-?9Q<Z!sA,:!vU0?!#{L$Q?8!vU2;Q<]!s[,<!vT0!s[%r!s[$!vT0=Q<a!s[,>!v&-u!vS0?Q<d!sN,@!sN,?8Q>t!sN,!s_$!s=%!$3:-M!~5'?BQ!$2|1N!$2|7NO!$2|4!s:'S?C!vK/D!$2|+!sH,E!$2|8O!sG+F!vd&F!t5&!st'G!$2|+!sS,HQ!$2q-<R!vk%<R!vk2I!$2_+!$?<'?J!$2_5QO!$2_4?K!$2_+!sF'S?L!$2_5R!sd+!s5'!sk,M!t3,!sM'S?N!se0S!s>+OQ!#Yt~!#Yt4fUQ=OO1S?!$&;,!'rd$f!$P`$O2S?Qf]!sL&R!sL,!$<0$f!$</&S?S!#Zh?!#Zt2Q!#Zo'!#Ys16PO2S?T!#Ys+!#['&>?!sQ,=U!#9d'!#Zl4!sn%7XO2S?U!sc,!#ZC$!#ZE'S?VQ!$+M2!#[D$kO2S?W!s:1jO2!sp'A!u-3>?O3S?XQ!$'u&!$'w3O3S?Y!#[SC!#ZQ-6O2f9!#Z6,!s2;2!sh<8!sh4>D!sc1!#\$E7!tU@!sV59!sV2!$UB0!%uo0?Z!#\AY!#[HJ!#Zv$2ZO2S?[!#[S>4}O1!#t6$!sX%oO2S?\!#[P,S?]!$'gZ!$Pu8;O6!u2G5\O2S?^Q6IQ!$UQ'O7S?_!#\K~!#Ge'!vM%?[!$,S%JO3!vc3<HQ93O3Q?^!vK0`!vKZ!#r+E>G!#I;G>G!vR4a!vR~!vR$!vL+C!vG8!z+&!3g:%2S?bO3Q>GO3S?c!#bQb!vWF!tM&:O2S?d!vb'!z\:<O6!#cF~F!vG'!vB+dQ?d!#eON!t#@\!#cQ9!vYV<M!#Og+?b!$Z~$?e!#PUM?e!|F%!#y~+M!s/&!|q%93Q6{!|k&!%q~/O8O8S?f!#dn\!#df$i2~4__x6!s4$~i304__x!sZ$30i314__x8!s4$1i324__x9!s4$2!#eFD!s%/!#eF'4!#eF+9!&&3$!#A<+g!#de%uf!#GK&S?h!#eZ+3KQ1Rf6!&9t%!#Lq&!#eg+5O2f:!sv/i!#?p+9!#?p$9!s~+j!#fZ/8!$8p16O2f;O2S?k!#f]+!sq':O2f?O2!sf+f:!s^,7O2f<!#g:3;!#g:&!#To$f8!#Q\$?lQ1Rf9!s3&mO!#U6&?m!uT1!sN$Q3Kf:!$G1$!sB'O!$q`3!uo'n!s;5!s+2!#g{B~pB113!sP$31!s+$2!#h;11uf[!vl$!v5&MO2f9fMfTf[f8p,1SfNfUf\f>f4fSf3fZf2fap+022OCS?!$;2/!s+$!#hW5i333H!#g2$33i343H!{?%34i352r4!s2$5i362q!s2%6i373H!s}%37i383H27!s3$8i393H!{x%39!sk':3H2!s`%:i3;2r3!s2$;i3<2q!s2%<i3=3H2!s3%=i3>3H22!s3$>i3?3H21!s3$?!tr'@3H1!t,%@pB!#je~!#jelO:S?p!#[a>>p!&?>8O2S?qeQ!s&'!#ZB+[Q>`!#ZB'p,!&T]&!#bQ'[7S?rQ>eQ!#`m`!&C'C!#6D$D!#`5+!&2YQ8r!}H&8F!#_X$!&2ME?s!viCrO2S?t!&@S-O2S?ueQ!s&'!vg,\Q>_!#^'+>sQ>vQ1d!#]9'>wQ>xQ>yQ>zQ>{Q>}Q>~Q?0Q?1Q?2Q?3Q?4Q?5Q!#X_1>2Q>4Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q!$+:1?7Q?9Q?:Q?;Q?<Q?=Q?>Q??Q?@Q!#V01?BQ?DQ?EQ?GQ?HQ?IQ?JQ?KQ?LQ?MQ!#R$$!#Qn~!#Qn7Q?PQ?QQ?RQ!#Q-R!#O]'!#Q7'?T!#OA2?X!#Pp'!$+\>?U!#Q\'!sj+!#PG'=TQ!$+L$!#Q+/!#O{-!{u+!#LyD!#KGD!#J3D!#HfD!#GK~!#GK09:!#GK$!#Fz6!#A,d!#@}$!#@u$!#@m$!#@eV?gQ?hQ?iQ!#?631VO2Q!#>},!#=&~!#=&$Q!#<CHpB213!#:n$!#</%!s+$!#;`$!#;s%p!#;l,!s+$:!s+$!sz$3<!s+$=!s+$>p!#;D,p!#;=~!#;=wv!#7RA!&Bn7O2S?weQ!s&'!#7T+]Q>^!#;=3!&B/$9BQ?r!#mQ%9BO2!#mNm!$4w$:O2S?x!#mYM2:!#mT2!#<y^!&HIB!~3%9;Q?x!#<yX9>!#<y%9=!u1$!#<yGy!xM<?t!&>b-O2S?zeQ!s&'9G!x@%!&>,-g03\RS?{!#<y&p!#}4%>YQ>bO3S?|O3S?}eQ?}Q6:Q6>!#}%$?~Q?|O2Q1IQ?~g03]XS@0Q20g03^_S@1Q7lQ6MQ2vQ2t!s/62zQ2wQ2t!%~|&S@2Q2vQ1?Q:<O1Q7EQ:<Q7tO2S@3!s?6!&Z1'@4!sD6}O2S@5!s?/!sM788O2S@6Q2w!s?'O1S@7!#:S+S@8g03`2S@9Q2KQ:>Q:|Q3g!y^$!#y<Q9O!#iY%@:Q!#y<-9!#y</@;!tK+2Q>QO5O7Q!wE$@<dQ@<g03a>S@=p,2fxQ20Q!w+%@2Q@8!tl&>Qp+06=!tnT:!tn+>!tn0:!tn1?!v9,@Q7Q!#{,$Q2!'s\%6;Q2Mg03bIS@AQ7sQ2PO1S@BQ2v!w]$W!#Cb$!s4&sQ2^O1S@C!s7'p!sN,4fO1S@D!s7-gO1S@E!s7&:6!s/'7!sI-jO1S@F!s7'qQ7w!&2t$@G!s:&83!sC'r!tS,1s!ta'g03cRS@HQ88!yY$!sJ7Q7WQ7\!s40]!s4+:5!s/'4!s/'!sO/a!s]0b!s40c!s40d!sy,2!s=-f!sK0g!sK,!u|-7i!sK0j!s4,!uj'9|!s/'}Q2w!{^%3!s$GS@I!sC?JQ2wg03dZS@K!#9K$87O1S@L!t=$uQ!%bL'!%b;'!%b&'!%aq':z!s/&!%az'3=Q:L!&3H%!s=/!#JF%!sB8A!s=84f!s=9g!s=9h!s=9i!s=9j!s=9k!s=86P!s=87X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9!xQ97!xQ97!xQ97!xQ97!xQ97!xQ97l!s=9m!s=%!%i}-!s$YS@M!s3,Q2vQ;7Q;9!s/'=!s/'@!s/'CQ2wQ;7!#7m$N!s]'w!$BH%;7O2O1S@O!sL'Q!$Bc$>TQ:<O2S@PQ6V!s4%Q>]Q88!uQ%!s=0\!#=+'4S@Q!sE4[Q7}!s\6Z!s\,!sB4YQ7tO4Q2wQ@P!#>f+R!s/$9S@SQ9L!#A:&:Q6Sg03e`S@TQ6>!&V'$2S@UQ6VQ!s9,Q!s[$O4S@V!#@I$@Ug03fiS@W!#<>+6M!#<A%!#>54@@!#=/%S@XQ!&W:&8Q@VO3dQ6Ng03gjS@YQ16f0O1Q16f!'Sj&IQ16f2O1f1f0O!'M?'3hHS@Zf3f2O2Q!s/$!&ta$@[!#e<-Q@Z!1~L$!s/%0O2!sh%16f3O1!sA$!#g?&@\Q@[!sB&4O1!t$$!sB&g03i2!4\[%3f0n20!$Hh&12!s-%0i3A2b2pB013Ai3B2b!#PH$!#Pl$}S@]Q!uR4@\pB113A!s+$!#O?$}S@^f0Q1<Q2LQ1QQ2KO1S@_!+u0&K!w@%!uM$!sK%!uO$Q1<Q@_O2O3d!+t,%wS@`f6f5f4f3f2Q7<Q?~Q?|!s+$!#F+&!$=2$>!$=2Y;!#A+'aQ!#A+-;!#A+0b!|v+!$=2/@cf0O3i3C1l!vE$Cf1Q@0!y^7XO7f0O6ON!'Pd-g03iVS@dQ@cg03j[S@eQ@SO1S@f!y9%qQ2s!vH$tQ!4G:$3k_S@gg03lgQ:>g03moO2S@hQ@f!#YS$zO3S@i!xm$!'O2,!2B+%S@j!#T>,0!tP%o2S@k!$N;%<Q@cQ@SO4!'RN:!2Dd%6!2DM$S@l!'RQ,!&NX$@cg0406S@m!uA&nO2O1g0418S@oQ@c!se$g042?S@p!sJ&qO!->r&!#le&!'Pe$!'T1/@d!xZ&?!xZZ<!xZ+r!xZ0<!xZ1s!xZ:tQ!w]0!w+5!+RC%S@u!w+2Q!w#+=Q@t!w#@!+Tv%6!+T_$S@v!w#5tQ!vr%Q@oQ@!$P>$Q!v`:!'WiF@!t@&>!'Wi8!s=%O4S@wQ!'Wl7!4SG%@x!s?-!'W<3=!'W<'=O!'W<_B!'W<@S@y!yX1f0!yT3A!yTZ!%JA'@z!yT0>!yT1{!yT:|!yTC!,}X%S@}!yT<?Q@|!yT@!-$3%6!-#t$S@~!yT5|!yT/|!s|&!yT3!vO0B!vOQ<j!v=0?!v=0A0!v=9A1Q@ff1!v=51J!#;X$!vC&!2M+%SA2!vC<@QA1!vC@!2O_%6!2OH$SA3!vC+1!vC&A1!vC-A1!sS%!vC2!|iGD!t8&B!|i9B!|i'A!'aW,!|VAA!|V+A!|VaF!|VBA5!|V4!y#+D!y#Rq!y#0A!y#16!y#8Q@ff3!x|86!x|-!,}<%SA7!x|<C!u&&E!~TZ!%Qm'A!&id0B!u<19!{=::!zH@!-%;%6!-$|$SA;!y9+4!zH':!zH/:!sS%!zH3!vC57!vC-!2SN%SA<!vC<D!vC&F!xGRv!v10C!v11=!v1:>!v1@!2W;%6!2V|$SA?!v1+5!v1'>!v1/>!sS%!v10!}QGH!t6&F!}Q9F!}Q+@!}QKE!}Q+E!}QaJf1O2SAA!}T?B!}T4!xp29!xp$AAO3SAC!xg<!#Gd&I!|+Z!%{6'AD!xy0F!xy1E!xy:F!xy@!-%A%6!-%&$SA!sC+f8!xy'F!xy/F!sS%!xy1!ud/H!ud&J!udQ;~!uR0G!uR1H!uR:I!uR@!2\i%6!2\R$SAJ!uR+9!uR'I!uR/I!sS%!uR-!{KGL!t4&J!{K9J!{K+K!{KKI!{K+I!{KaN!#9vBL!#9v4!x6'J!x6&L!ztZI!zt+M!xH0I!xH1N!#:89!xE>!-$j%6!-$S$SAO!w:+<!xE&!u0%M!u0ZJ!u0+P!u00J!u01Q!zR:R!yi/R!tw%!yi0!uL9!2a]%6!2aF$SAS!uL+=Q1Q!#lQ$AT!sH,O4SAUf!&&]$2SAV!s~0!sd3!v2+N!v2ZK!v2+W!v20K!v21X!v2:YQ@B!v2+Y!u;&wQ@K!{@$!v7A!+]G%6!+]G1>Q!v+%!+]G&SA!26]%ef0O1QAUQ@]Q!#Xo'QQAT!#Xg&P!#Xg2Q!#Xg'AT!#Xg0A[!#8;&K!sP$PQ!52C%<!sm$dO3QATO3SA\Q7<Q1=QAT!}7$!u@9!-$w%6!-$`$SA]!uC+@f0!s?,O4i3D1bpB013Df1Q2Qf0O6SA^!s~;P!s~&N!v@1?!#40%N!v@+_g043BSA`!#5'C!2f2%6!2f28!s=&O4SAa!#5'JO!#5''O!#5'`!2f-ASAb!#5'-f@Q9N!|&1!w=-!uE&!w>'SA!'5i/f@Q2RO2SAd!5&U-Ae!sJ3TO2SAf!#TU,Ag!sI3WO2SAh!v23N!v2+N!v2,SAi!sd3[O2SAj!t//k!sI3]O2SAlQ2_O3SAm!sD3bO2SAnQ2iO3SAo!sD3lO2SAp!':X$Aq!sD3qO2SAr!'7k$As!wZ01JfB!#G',!-/P5SAtO2SAuO2SAvO2SAwO2SAxO2SAyO2SAzO2SA{O2f0Q9NQAeQA{g043\SA|!|]$d!#4l/Q!#4lP?C!#4Z/N!#4Z0}!#4Z9~g044:SB0Q@J!xn$O2O1!xo+f<Q2RO1SB1Q6:!uz$!y0'2SB2O6QAe!~i&!s?'!s2$IQ1=f0!y]-!~<%QB2Q1JfA!t6$!~D$B3i3E1ApB213E!v2$gQAzQ!v,&!'1W&A~Q!tn&T!tn+!y2$f<Q2TO1SB4!tm+!$'H&B5O6QAg!tl+!#|\$!tk0!yu&!tj%SB6QB5!tm&TO2SB7f!&eq%!th&iQAy!th'h!th4W!th,!{W0?CO2O1SB8f<Q2WO1SB9!tz&B8O2SB:!+<S$!s{%B8O3SB;!u',!#3V/?F!t0%!u:0!|o/P!|o+P!|o,!#6W%T!uQ&W!w@'<!uQ-kQAx!uQ'j!uQ4[!w;5[O1SB=Q!w'%k!w'2!vh/[!t='>!t=-mQAw!t='l!t=4]!t=,2^O1SB?f<Q2]O1SB@!vY'?O2SBA!vY,lQB?O3SBB!tY&B?!vE/2_!z@+!#;l,B?Q2!#mU'^!#;l1B?!#;l'2!#mU0!uO&]!uO'C!uO-oQAv!uO'n!uO4!#7P$1Q2if<Q2bO1SBD!uG&2iO2SBEO6QAo!u9&2i!u90i!|S,E!tQ&b!tQ'F!tQ-qQAu!wV'J!#3L$!55z$!sr-m!y++yQApf8Q2l!u~$tQ2u!54u,!558-xO3O3SBG!#9n%6SBH!t=$sQAt!uh'r!uh4q!x9'ef<Q2qO1SBI!}`'eO2SBJO6QAs!t~'e!tt/1e!uh,J!uh&q!uh'K!uh&2sQ2{f:f1g045>f1QBGQ2yQ6Nf0O5O2i3F2Hr!sl$FpB0120SBLO!'EY5i3G3Hms!s|$!%W}$wi3H4__rc!s:$H!sj$Gi3I4Hinv!s4$If1f0O2n211100001012!#uQ%!t:$wi3J3Hf!tM%J!sSEK2HR!sR$K!sRC!s+$1!sL'0!sL-122000i3L1e!u-$Li3M5Hacc!uQ%Mi3N4Hac!uK%Ni3O4Hsok!s4$Oi3P3Hfb!s3$Pi3Q3Hv!s3%Qi3R5Hpin!sk%Ri3S4Hsc!$Z#$Si3T4Hsc!$[{$Ti3U4Hneg!u?$U!#wy$!%Cs$}p!+Bf$O2!'^Q&!'UT,Mp+065!#;6P!+B8'!+E|+!+B,'!#;,2BMO3SBNQ!+>{+!'Tt'!'U-'!+=],2zQ80Q!+=K/BO!sE'VQ:8!+=08BP!s{4!+<k$lQ4kQ88O4SBQ!s@-pQ5WQ4kQ7sQ5YO1SBRO4SBSQ!'W31!st3!+=a&@LO1SBTO4SBU!#~u'3SBVO3SBWO3SBXO3SBYO3SBZO3SB[O3SB\O3SB]O3SB^O3SB_O3SB`Q!+4lGQ!+4gZ!+4U'!wq+!+4J+!wq4a!&dd$Bb!+4ODBa!+4O@BM!+4O/BNQ7xQB_Q!'x0KBa!'x0NBaQ!'x0-Bc!te>x!te1zQB^!'x0/BM!$D},BdQBdO3!sk4zO4eSB!sn/~QB]!'x0KBa!$^[$Bf!'x0DBa!'x0@BM!'x0/BNQBOQB\!%t10!$[8,!&153Q=T!&0/$Bg!%'23!$M/'!'vmbHQ6y!'ui+!$YOB!'v0,:d!&%~W!un/8^Q96Q9!+Z$%f3O2SBh!#J\'!s+/!%ks7Q!'s^2rQBd!y@&81O2!wV5BO!wV1PQB[!'s^6m!'s^~!'s^ClO2SBiO3SBj!w]&SBk!soABj!'s^a!tB$!s'$mQ1uQBl!$R<E!|bM:8!#38;!~q?BP!~q4ZQ!~;/BQQBY!'sB/!+yL/!s/+fB!'s@%!s@+2!'s?&!sI+!'s>29@Q9Af0!+zA+!'qo3!#<T+@!'qS$!s7-!&<VG!%k'%W!t\$YO2SBnQ>?!$f''=U!~]&o!~]=!%4E$91f1Q=[O4SBp!&:Ww!&$U$z!+xE%!%''$4O2SBq!%'''gO7SBr!#3GB!+9e-!%+kpI!+OZ,Bs!$[RF6{!%-v%6wQBqO3!&922Bt!%&wD8HQ:hO7!$g,W!&8c<1rQ5zf1!%fK$SBuQ1qQ<Qf5O2SBvQ1qQ4K!$}^%2Q28Q1Yf!,3c$3NO2SBw!#qH$BhQ1uf!+sm&!#6UL!s+$!'<Q%5}!&\|%!->b'!|>+zp+03mp+04E!%{V/!'v$%!~{GBfQ1l!#<TD!'u}?BMQBQ!#7|0SQBX!~s/!/9w&Q5Y!3lW$!~j%5YQ!~d+5Y!'~v4!$dG_!|?%!~2$xQ8EQB!$dGD!tW&Q5YO3!$dE15wQ5Y!#3m'!s1$!ttK!%6I[!u$-!#9p?x!'EV/!uW?!%M&'YO2Q1uQ5Y!zZ&!+q24!yVJbQ5W!yVEBR!yVBS!yV085QBWQ!+/ZKBa!+/Z>!#:}>!+/Z-!#:}%V!#:}0!#L3'Q!+#^HBf!+#^DBaQBT!v/BUO4eQ!+#Y$BN!+#Y4!s$'!'}b+!s]$!'~C'B`O3O4SByeQByQ!+#W3Ba!+#W'BU!#O82!#OJ'!#O\'!#P/+!sJ'!#Pd'BOQ!+#G+!s$'SBz!+#O2BaQBzO4SB{eQB{Q!'v\u!#>9'!'vQ+!#O,3|!'vS>B|Q!'vC=B|Q!'v3=B|Q!'u{=B|Q!'uk=B|!'uk>B|Q!'u[=B|Q!'uS=B|Q!'uC=B|Q!'u3=B|Q!'t{=B|Q!'tk=B|!'tk>B|Q!'t`=B|Q!'tJLB}eQB}eQ:;QB|!yS%:>O3SB~eQB~Q9NQ!'l\$!'l;$!'kx$!'k81!#E3'2SC0Q1u!y^,:BO2SC!s?$2Q:SO2SC3O2SC4O2SC5O2Q!'gG'C5Q!'_]'C4Q!'[A'C3Q!'RV$!sg$!s/$0QC1Q!&FA`!#9G9BsQ8Z!&}H1!&ExM1!4=w%!'fV&Q!+ao6f0Q3!3N-+p+04HO!'TD8!#HFGBnQ8{O3Q!#H,>!#GuD!#Fq}<JQ!#EY/:X!#E=_B!&|H9BuQBvQ1qf7Q!#Di$uf3!'g20!#DaI!s+$Af0Q3X!#DjA}p+040!x0%!#Tr/O4Q!'V4+!'V60Q!'V1c!|j,l!#7J:C6!'V$$C!,5l%C7!'UW9C6!'V$$C!%j2%C8!sO>{O2SC!%I5$QC9!'V$9C6!'V$$C:!sO&:Q!'V$8C6!'V$$C;!sO&;!tI=@LO2SC<!sO&<!'VQ6O2SC=eQC=eQ:tQC!$wX$!$rdH!$jM'8!vE$4SC>!s@3@L!'Uq$C?!$jj1SC@O2SCAeQCAQ:~Q!'U[Z!'UI'!xL+!'U>+!$8c2:!wO$BeQCBQ9NQ!'U;k!tI,5!yo<CQ!'S[/pQ5W!'U$$CD!'R{$CEO4SCFQ!'S[0CCQ;>O4SCG!s?5!'TT11l!'TT$CH!sw&IO4SCJ!s^A!#l#$;<O3SCK!s^&LO4SCM!tW6DO4SCN!'Tm$COO2SCPO2SCQ!'Tr/XO2Q!'Tg~!'TgEWO2O3SCR!%<c+!#:$L!'Tg2WO!#SC-!#:&'Q!'TV1!'Qd6CC!#k~$CS!sm&!#Tb$QCS!'Qd/Q;MQCCQCD!&7-5CE!&Xn0CC!&7'+CEO3SCT!&7'$CCQCT!&7'4CFeQ9NQCGQCQ!{Y$RQ;S!&XP}!'GJ1fDO3SCUQ!'G/';!&hL+CVQ<!&Q[$!&R,v[!s+$\Q!&dH6CC!&dH$CW!&;f0CW!&;f3CC!&dH/!&d:0CCQ!&d+&!s1%!wE5G!wE%JQCP!wE$zQ!&cyn!#TtFj!{kW8!{k,f1!#ZB$!{j7!&dJ1!&aZ6CC!#p_$CX!sm&!w2'X!&aZ3CCQCH!{j7I!{j>IO3SCY!{j,Y!wK6J!wK%MQCO!#4V+1o!tZ+1n!xf,!|&~CUQCV!&aTl!&aD~!&aD'BiO3SCZ!#r|2!&aD/!&`5x!yC%!&`5'!&__[nf:!&__^!s+$!&_\~<T!'X?'C[!&_\,mQ!&_\+n!&,b%!sN'\!$A\+SC]Q<Z!sA,^!&1$/C\!#D$%\!&1$0C_Q<]!s[,`!&1$/!s[%r!s[$!&,;-CaQ<a!s[,!'=A,1nQ!&+},CcQ<d!sN,d!sN,C\Q1m!sN,eQ1n!s=&2!&_\~!&_\s!',o,!'+WD!''XZ!%VlKCZ!&X2:!'$9n=i!%Ut/3!}X$Q!'#e,!'#4NQ=!%U>K!%T6~!%T6k!#;=6:8O2SCf!#?I1f!#?I6CK!#;=6L!#;==LO3SCg!#;=+g!#;=5M!#;=$N!&uq%=yQ!&uS~!#:}%!&nf~!&nf%!&XA6CC!&XA$Ch!w62h!#CY7!&XA,!&X30CCQ!&W}&!s1%!vu5N!&W}-O4Q!&Wz,CCQ!&WT$CEQ!&Wo1CI!s/'LQ!&We&O3SCiO4SCjeQCj!%Y|&!&WQ?Q!&WLr!&W:'!#Qz'!&W/+!#Qz1f!&W11!&Vz6!&Vp=CkQ!&VQ'!&V,'!&Uf=:8!&Uf2ClQ!&Uf>l!&Vc&Cm!sN=pQ5W!sN+nQ>`O3SCoO3SCpO3SCqO3SCrO3SCsQ!&P;u!&P%'!w4,o!#V0;t!#PL%u!&O{1CveQ!s&'!yJ%CkQ>ZQCrQ!%u[@Ct!%u[;CweQ!s&'!sz,[QCqQ!%rl@Ct!#IV%x!%rl1CyeQ!s&'!sx+ClQCp!%rl3o!%rlaC[QC]QC^QC_QC`QCaQCbQCcQCdQ!#?J1!%rl~!%rl~!%rl]!&B0,!%q6~!%q6~!%q6\Bi!%q6~!%q6~Rf8!#B@$!%q6~!%q6~!%q6~!%q6~!%q6P!#5qA!$@F7O2SCzeQ!s&'!#5s+mQCo!%q34m!&,J$Q!&,Ef!$D5B!|G%Bj!&,E[Bm!#BW%Bl!&,EJ!va<Cx!$8+-O2SC{eQ!s&'!vT,n!&0x-!&lJ&X!vS&>d!vSe!vP@!&jS$!#h9'!v}GCR!v}+!&jEU!&j;$>jQ5WO2SC|!#Fi+|!w8%!&i~E!w9=u!$5g-O2SC}eQ!s&'!#>V+\Q>_Q!%yp@Ct!%yp;C~eQ!s&'!sz,]Q>^Q!%uE=Cx!%uE1D0eQ!s&'!%uE$Ck!$3q4!%V@+Ct!#EJ&YQCsO3SD1O3SD2eQD2Q6:Q?~QD!-0^%?~!%U6+3!,wy&@LO1SD3O1O1SD4!%u@9!%u[4!%uR-O3SD!%t\0!%uI/!%tj0!%u->@6Q!%u<3BRO2Q!%u`ABTO2Q!%uP-!td'6!%^B+C@!%uQP!%u?'!#FR'!%u4,3O2QCiO5O7Q!w5%7dQD7Q!%u10D4QD5QD6!tL&Cip!%u1N!%tw'!tN,?!uQ/8!%tn9Q@AQ!%ta9!%tY4!%tQ'!%tI=!%tA'!%t6>qQ88g046IQ61!$[E$!%rW&@HQBT!%t>$!%q6?D9Q!%-x%QD!t-%!#}CH!#}2'C?Q!%gz-!%g|'CDQ!%g|1CH!s/'KQ@!%6#+!%gd0!%gY1BT!%f_'!%gC4CnQBR!%g#4Cm!%h87Cl!%gZ,!%g5%!s$%9SD:QBz!#30&:Q!%f~3!sF$O4SD;!~1%@UQ!%fy'!}t%!z1%!{]5D8!zr&SD<Q!%fy+D;!%fy$Q!%c25D1!%c2d!%bx'!{,,b!wi-!#P%/D=!$K4&!%bj0!uO/D<!%bj6Q@dQD=Q@eQD:O1SD>!%b`7Q@gQ@hQD>!z]%zO3SD?Q!%b53!%=B+<QD=QD:!%6B1!%an5D=Q@m!tJ&@O2!%77$D=!sj%@p!s@&A!%a_~!%aM'!w/,s!w/<BQ!vA0D?Q!%a,?DB!u|6!%`k4DBQ!ut-B!sb&A!%`kD!%`+;!-8g6=O1!%$B%3Q!%^os!%^]'!vd,{!vd<C!vd5!%^=>DC!vd6!%]{4DC!vd/C!sb&A!%]{v!u[+!%]p+!u[4DQD>!%]r,D?Q!%]U?DD!u[5!%];5DD!u[/D!sb&A!%];<A4!y9NA!y9-!%[Rv!vV,6!vV:QD>!%[I,D?Q!%[+tA!$Mz3!%Zg+!x44E!w\6!%ZO4DE!w\/E!tk%!w\3!uI,!%Z2|!uI,=!uI<F!uI6!%Yg4DF!uI/F!tk%!uI0!y}1@!y}NE!y}/!%W{7D?Q!%Wgt!%WU'!vD,E!vD<G!vD6!%W24DG!vD/G!tk%!vD1!%W2n!u/,H!u/<H!u/6!%Vg4DH!u//H!tk%!u/-!xK1K!xKNI!xK/!%T~t!%Tl'!v&,N!v&:!v#6!%TIi!%T7'!tS,Q!wW<I!w0/Ip+06K!w00!%S1y!%Rw'!tr,X!tr<J!%Rn,DJp!%Rn8!%R/3A[QA\QA^QA_Q!%O&-!%NC-!yFD!55@$2SD!t:%!%MD6!%Lt$!%LV-!%LL%!sv7N!z>,SDLQAzO2SDM!%IH,DMQ!%ICo!v~,}!v~<NQB0QD9!%I54QB1Q!%Hu&B!#cu$EQ9NQ!u0$!%H42!sm,!%H4-!u{-5wQ?C!+?g&1SDOQ!%HF'DOO2!%Bl+fQDOO3!%DD,!sk2F!+8g&DP!%Hb4!w<7P!w<,pB013Dg047QQ2A!t/'QQDPQDK!%CT%1=!#i:%1QO2!%-@6!wM$!$YZ$BgQ!,~ZE<E!-:j-f1Q90O4!%-I_?bQ!,}4-!$YkY!#a7@iQ6!,Eg'!${L$hO2Q!-61,!+[<1!$y{G?b!'&%-6{Q93!-5nM!s+$!#oD4>!wf3!%08%!#n]&2f3O2!s/%4!%S{/!#nGB!,}a-!ye+QO1!zH%!%a#'!'>g'62O!4D_+fXp+04J!-5+0O8Q!%P%G!|],!%P%&B8QB9QB:O6QB;Q!%N?C!sg,!%N?1Q!%N8,!%MnC!sl,!%Mn&B?QB@QBAO6QBBQ!%L-C!sg,!%L-+QBDQ!%Kt&!%KD4!%J9=!ss,!%J9+QBIQ!%J#&!%IO'!%Hu8!sC$!%Hn%!s2$!%Hf%p!%H^Gp!%HWGp!%HQg!tl$L!s+$M!s+$N!s+$!{~$3P!s+$Q!s+$R!s+$S!s+$Ti3V4Hpos!tR$Vf0O1n200213D!t,%2!t6$!s'$i3W2b!t5%W!s+$!5V_F6!5g:%6!5g:86!5g:I5!5g:>5!5g:\6!5g:Oei3X5RD15!&~]$Xi3Y3Hw!w:%Yi3Z5Hw3!#v^$3Zi3[4Hlen!s4$[i3\4Hbsu!w,$\i3]4Hw!#|7$3]!xA7!xg/i3^3Hsx!sS$^!sS?212|i3_4C1!+`8$3_i3`3C9!#3>$`i3a4C!u2'ai3b2Q!tP%bi3c2Q5!s2$c!t/+0!t\;d3Q16!sS$d!%PqDe3Q17!sS$e!sSEf3Q2!t$%f!sSEg3Q2!#=2$g!sSEh3Q1!'4Q$h!sSEi2Q!'4o$i!waEj2Q!s~%j!sREk2Q!$%x$k!tREl3Q!$&M%l!sSEm3Q!$'$%m!tTEn3Q2!uU%n!ycBwi3o3A0!%S|$oi3p3Wao!s3$pi3q4Wlb!%TM$qi3r3Ww!s3%ri3s3US!$%V$si3t3L7!y}%ti3u4L144!s4$u!uMEv3L4!v{%v!sSEw4L16!sT%w!sTEx4L17!z%%x!sTEy4L18!u,%y!sTEz4L!|t$013z!sTE{4L16!x'%{!sTE|4L12!sT%|!sTE}4L12!v2%}!sTE~4L13!v2%~!sTD404L19!u\$40!z3D413L4!s3$41!t%E23L6!w4$42!sSE34L11!tV%3!sTE44L2!s4%44!sTE52L!sR%5!uXE64L10!u+%6!t$E73L8!w_$47!sSE83L5!w^$48!sSE92L!t#%9!sRE:3L8!uW%:!sSE;4L22!uW%;!sTE<4L20!tW%<!sTE=4L2!#9J$4=!sTE>4L2!#<'$4>!sTE?4L2!z:&?!sTE@4L2!w3&@!sTEA3L9!sS%A!y8?2!sS$B2G!u'%Bi4C2G1!s2$C!s^+0!s^8|i4D3_H!s_%Di4E3SST!s3$E!zREF3SPB!sS$F!sSEG3_H!tb%G!sSEH3_H!vr%H!sSEI2_H!sR$I!sREJ3SSS!sS$J!sSEK3RTC!sS$K!wEC!#F%E2!0y$%2!0y$82!0y$I2!0y$>2!0y$\2!0y$Oe!yG'L2A!z`%L!z$?!vn%M2A5!sR$M!sRC!y>2!sL?!y7D!y1KN2A!z^%N!sREO2A!z]%O!y/g<!y/&:!y/9:!y/J9!y/?9!y/]>!#L2P4P3HHIpB214Pi4Q3Hfl!s3$Qi4R3HKF!s3$Ri4S3HIN!vc$Si4T4HOU!#4#$T!y_EU5Hstrm!sU$U!wtEV3H!#4V%V!sSEW3HHD!sS$W!sSEX3HPV!sS$X!sSEY2HW!sR$Y!sREZ2H!#4U$Z!sRE[3Hsp!sS$[!zLCi4\2H!#5%$\i4]4HGR!vd%]i4^2MF!s2$^!tAE_3_H!~U%_!sSE`3_H!~V%`!sSEa3_H!#>D$a!sSC!y>Eb3_H3!ss$b!sSC!sL$D!syEc2Zs!sR$c!sxH!#;2C!sL$!#4re2!sL'bi4d2MP!s2$d!w6Ee2M!z#%e!tRHD!sLH!ul~!ul1!u:%f3Hsc!sS$!#U-?!{g%g4El!/FR$4gi4h3Eh!s3%h!xjEi3Ew!sS%i!sS=i4j3HS!z4%ji4k3HRZ!s3$k!t/El2H!#4V$!#TC+0!u>;m3H!u=&mi4n4Hstr!s4$ni4o3P1!#:i$oi4p2P!}`%pi4q3HRG!s3$qi4r4HSPL!s4$ri4s3HA!~]%si4t3HDI!s3$ti4u1X!s1$ui4v1!#34$vi4w2m!t1%wi4x4reg!tZ%xo").
Qed.

(** * f + 0xbec (_tr_flush_block's return): block_start := strstart; strm = s->strm, strm->state (= S); to the inline
    flush_pending's _tr_flush_bits call (ret f + 0xc48) *)
Lemma litfbr_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 (S / 2 ^ 3) ->
  getr regs 2 = zw SP -> getr regs 23 = zw 2147450880 ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 9 = zw (S + 172)
  -> getr regs 26 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0xbe4)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ getr R 10 = zw S /\ getr R 8 = zw S /\ getr R 24 = zw strm
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_slow + 0xc40)) : word)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 24]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_11 ()) [] "#85Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1Eg008:S1Ff2f1f0O<g009RS1G!s]:Q1EQ1Ff2O8g00:fS1H!sO%5flush!sI$f3O4g01gSS1Ig00ILS1Jf4g00AkS1Kg01>eS1L!tS'?JS1M!vC11!s%$!vn$NO1S1OO1S1P!ur%QO1S1RO1S1SO2S1TQ!sc01!s%-!w1&UO1S1VO1S1WO1!s$%S1XO2S1Yg00o1S1ZQ!s%7g00oPS1[!sW%\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bg00BHS1cp,1Sg00BeS1d!th'!tV&e!s6$!tf,fO2S1gO2S1hO5g00=LS1i!xb%=fS1jf7g00>gS1kQ15Q1eg00?hS1lg00@DS1m!s<%O2dO3O2g00@gS1nQ1TO1S1oO3Q!ss$Q1jf8Q!si&MQ!vh%pQ1lQ!sg&p!sg&Q1nQ!wM3!s%D1!s%CWO1S1q!w='!s$/S1r!s=7!sE,s!s,%tO1S1u!uE/9!uE-!|P$v!uE-v!uE/KQ1cQ1Kp,1S!y<7!}:$wO1S1x!tE,yO2S1zQ!w_%{Q1tO2S1|O1S1}!tS/:!tS-!si$~!tS-~!tS0!tM2!tJ%2!{E%20O1S2!ul,22O2S23O1S24!t=/;!t=-2!sg'!ya+25O1S26O1S27O1S28!tZ,28!v/423!uT%29!uT%2:O1S2;O3g00CBS2<g00C]S2=g00D9S2>g00DWS2?f9O1!z$$F3S2@Q!s7%Q1dQ!{A&WO1S2AO2S2BO2O2f9Q!#46G!#3W%<f;f:O<Q!tN$HKS2CQ1J!zQ71!s+11!zH42Q!v/%DO1S2E!yl02F!s,%GO!z-32H!t::1Q!sT7I!th=!s/$!t7%!s^5Jg00J`!v$=O6S2K!vM1g00L1S2Lg00LNS2M!sV$O1!tO$!x]$NO2S2Of<f;O;!v]%MmS2P!wAM=f<g00O>S2Qf;O1g00PXS2R!s2&R0S2S!s2&SHS2Tf;O1O?Q2<Q1ig00T`S2Ug00U>S2Vf;O1Q2V!tr&O3!sL%Q!sG$VXS2W!sG%W!sG,!sD$Q2M!s?%!uT'O3O2O2!z+$X5S2XQ1>Q1>Q2XQ1BQ1B!u]%XOS2YQ1Jp,3RNGg00YWS2Zp,2fxfA!|@$<!~V4!xL4!yf0!s%$!}K%[O1S2\O1S2]!x11^!xD5_Q1lO3S2`f?g00ZXS2aO5Q!tY'1!tY4!#6#4!{%4!s%&NO1S2b!t4%c!tG3!tS1d!tS&ef0Q2aO5S2fO4!wF$!}<N@f0g047nS2gf>Q2?f>O1O2!}M$Q!#>QB0O8S2hQ2<!x]$26OS2!xJ$1IQ1JfB!#?F%5Q2=Q1Tf3O2S2j!s3$Kf4g01AcS2kf3O1O2!s|$O2S2l!sc&6f5f4f3O5!#A&$!#A0%2m!s/%i201vpB1120i211w!s1$1i221a!s1$2!zD&!#6J$1!#6J+20O1!vT&nO2Q1np,1SO1O3S2o!sZ9v!sU&p!sU2q!t1;12Q!#47$r!t9+s!sb$g015jS2tp,1p!x/%uO3S2v!so<3!sg+wO2!yi7!yr-!zc7x!sd&yO3S2zQ16Q15O1S2{!}}%^JS2|g00^jS2}f0g00`1S2~Q2{Q2wQ!s/&p!s/'n!s/&!tm,N!tm&!sH'sg00`QS30Q2{!~-$!s$&S3!#9;$a1S32O3S3!#;,,3f1O2S34Q1jfCf1O2O3!xP'31r!x:$!~v&!s$,i241MpB0124O2i251R!s3$5O2f0Q!#9;$2HQ2IQ2JQ!#6Y2Q2Of>f=O;!zs$!#60M@f?Q2Qf>O1Q2R!s,%S!s,%T!|@$?!#5N'Q2V!s?%!#5j5Q2W!sB%!#5e6>!#5e6!tvSAf@Q2Qf?!tv%!s,$S!s,%Tf?!tv4?!tv>?!tv;?!tv5Q!#7V6Q!#7Q,!#5q'EQ2`fCQ!#6,$!#4]UDf0Q2gfBQ2?fB!#4X+!#44&Q!#4/-F!#4/+m!#3M'12!s+%1!#3/+!~Y%!~0%!}E%2zQ2{Q!zg+!z^%G!zj%5!za'!z\9!zW'!zR/!x-NCfBQ2QfA!x-%!s,$S!s,%TfA!x-4B!x->B!x-;B!x-7!s{-C!s{>C!s{;C!s{3!y%MIQ2`fG!y%]H!y%%FQ2?fF!y%BJ!y%qK!#4a-!x~L!w0+E!w0>F!w0;F!w05!s]-G!s];G!s]1!weMMQ2`fK!we]L!we%JQ2?fJ!weBN!weqO!we_WfI!vj;J!vj1g00aQ!#9mCLfKf=!#L]&bVS36!sY/fL!sR'fKO8!sK%caS37Q1!sB&fK!wB$g00dkS38fKO1!s5%fBS39!sM'p!sM,gKS3:!tY+fL!yw$g00hRS3;!sz%g00iVS3<!z:%3;fLg00j^S3=!#@3$Q2OO3!#WH$kkS3>!v|$A!sw&0O1g00lDS3?Q1@O1S3@O3O1S3AQ!sP'fNf1O1Q!s?%!#=o&61x!wR$6!wP1!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!zI%38fL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|^MRQ2`fP!|^]Q!|^%OQ2?fO!|^BS!|^qT!|^X!xC2O!xC+N!xC/P!xC$O!xC+O!xC/P!sV$O!xC5P!x2+P!xC3P!xCAR!xCH!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!z/MVQ2`fT!z/]U!z/%SQ2?fS!z/BW!z/qX!z/Y!wy$S!wy$R!wy+S!wy/T!wy$S!wy5T!wh+T!wy3T!wyAV!wyF!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!yPMZQ2`fX!yP]Y!yP%WQ2?fW!yPB[!yPq\!yPY8fV!wd/X!wd$W!wd5X!wS+X!wd3X!wdAZ!wdD!tK'Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!y/M^Q2`f\!y/]]!y/%[Q2?f[!y/B_!y/q`!y/Y!wX$[!wX$Z!wX5\!wG+\!wX3\!wXA^!wXB!t61]!s}+]!t63]!t6A_!t6>!xfMbQ2`f`!xf]a!xf%_Q2?f_!xfBc!xfqd!xfY!wC-_!w2+`!wC3`!wCAb!wC@!sh$a!sy3a!syAc!sy<!x<MfQ2`fd!x<]e!x<%cQ2?fc!x<Bg!x<qh!x<Y;fc!w-3d!w-Af!w->!sf$e!sfAg!sf:!wlMjQ2`fh!wl]i!wl%gQ2?fg!wlBk!wlql!wl[g!vsAj!vs:fV!#_ROjfiQ2QfhO1Q2R!s,%S!s,%Tfh!#_R%g00lfS3BQ1Jfjg00miS3C!ti&!#kj'ZQ1[O1g00ooS3D!vs$Qfi!#|&$11AS3E!s:/O7!yQ$!sy'12SS3F!sy'eQ1\Q!sj&R!sV%Q!se&R!se93YS3G!se7S!se1S!se-g014_S3H!sj$Q!#nQ&!vD&1SQ2T!sS$6!sQ%70S3!y5$j!sH$!sD'4!sD%89S3!sA33!sA%9US3K!wVMkfj!sg'<g01:jS3L!sK$!vY&!uy&!uA&!sQ'5!ye/!|eMoQ2`fm!|e]n!|e%lQ2?fl!|eBp!|eqq!|eY!yH$lQ!z};!yM'Qfk!yM/!s5&!z4/mQ!zn;l!zn1l!s`6!zi:!s`0S!s`0!zd$m!zd9l!zd&Q!z_%m!zD+l!z_&Q3!s<3!#8G$!zUNnfm!sb'<Q!zP-l!zP%!s,$!u$$!sL'!zP2!us'n!vU<m!vU1m!vU3n!vU<!s`0S!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!}}WsQ2`fq!}}]r!}}%pQ2?fp!}}Bt!}}qu!}}^p!yb<o!yb1o!yb3q!yb<p!yb1p!yb3q!yb9p!yb1q!yL+p!yb-!s<1!ybTrfq!sb'!yb0p!yb%!s,$!u$$!sL'5!}77r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|SUwQ2`fu!|S]v!|S%tQ2?ft!|SBx!|Sqy!|S^t!x~<s!x~1s!x~3u!x~9t!x~1u!xh+t!x~-!s<1!x~Tvfu!sb'!x~0t!x~%!s,$S!s,%!sL%5!{o0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$S!s,%!sL%5!{3S{Q2`fy!{3]z!{3%xQ2?fx!{3B|!{3q}!{3Y!xB$x!xB9w!xB1y!x++x!xB-!s<1!xBTzfy!sb'!xB0x!xB%!s,$S!s,%!sL%5!zO-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$S!s,%!sL%5!z#Pp+01@Q2`f}!z&]~!z&%|Q2?f|!z&Ap+01A!z,pp+01B!z0Y!{c%!we+{!w{-}!s<+|!w{W~f}!sb'!w{0|!w{%!s,$S!s,%!sL%5!y`+Jf~!tJ+}!tJV!x?$f~!se'!tM0}!tM%!s,$S!s,%!sL%5!yHRDQ2`!w?$!yK\p+01C!yN$!y%$Q2?!s-$!yTEE!yTtF!yTY!{2%!wr'!w=$!wuZC!vi&T!uy'!w{/!s:&Q2R!s0+S!s0+!sX+5!yT&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!yNPH!yN&F!yN`G!yN+E!yN&E!yNEI!yNtJ!yNY!wiQF!u]&!w7$D!wi$2<g01<<S3M!sG$O1Q2<!sz&!s6+Q3:g01=SS3N!t1@!t#&EO1O8!vy$!si%!#g}%!wq%!$i%%Q1EO2S3OQ1E!#cR3!xJ$!#rb@!yo1F!yo+F!yo+F!yo+F!yoTL!yo&J!yo`K!yo+I!yo&I!yoEM!yotN!yoU!sR%f0Q!y'%H!y'2I!y''Q!x~IH!x~'!|I%!x~/IQ!xq=K!#xUB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#tb>!zQ1J!zQ+J!zQ+J!zQ+J!zQTP!zQ&N!zQ`O!zQ+M!zQ&M!zQEQ!zQtR!zQ]!xb,L!xbRL!xb'N!un%!xb-M!xb>O!#zFB!tNKM!tN'O!tS$!tN/N!tN>P!#vk<!z01N!z0+N!z0+N!z0+N!z0TT!z0&R!z0`S!z0+Q!z0&Q!z0EU!z0tV!#5[^!xPKO!xP'!wV$P!xP/Q!xP>S!#|=A!wK%!sf=T!#|=:!y61R!y6+R!y6+R!y6+R!y6TX!y6&V!y6`W!y6+U!y6&U!y6EY!y6tZ!y6_!wh$T!wh>W!whIU!wh+U!wh+U!wh+UO1O5g01?B!w#C!%+s'ra!w4/,2HH!vv&<Q2=Q1E!sD$O2Q2=!sN&!$y|'qO1S3PO2S3QO2S3RO2S3S!sa,2>p,1SO2S3T!$n:$p,!$~\2!$yT-P!$jf33UO2S3VQ!t,%WO2S3X!t,'@Q2>!#w8'!tl$Q1K!#wI+2LQ1e!$[%,2S3YO2!sp$O2S3Z!tt/!#m$'!sm,!#m9&!s[0[!s[1G!s[3G!tJ1W!tJ-\!sm-]!sm1=!sm3!$'F,!s[,^!s[0!$o1'2S3_!s^&!s:'!w#4UO1S3`O1S3aO1S3bO1S3cO1S3dO2S3e!v|&fO2S3g!t4/g01@]S3h!yK$!to/!s8'!tD$kg01BCS3iQ2Ug01BcQ2T!uo'!tn$jO1S3kg01D>!sA/S3lO2S3mO2S3n!u]+o!tL/E[S3p!tL-@!tL$!s8'!#hB$g01F`!tA3qO2S3r!s{+sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3z!#6E%SQ3z!#56O]!#56%[!#56_\!#56'Z!#56%Z!#56D^!#56s_!#PlX!vS%<Q3XQ3y!v\Pa!v\&_!v\``!v\+^!v\&^!v\Eb!v\tc!v\Y!vS%<Q3ZQ3x!v\Pe!v\&c!v\`d!v\+b!v\&b!v\Ef!v\tg!v\Y!vS%<Q3[Q3w!v\Pi!v\&g!v\`h!v\+f!v\&f!v\Ej!v\tk!v\Y!vS%<Q3]Q3v!v\Pm!v\&k!v\`l!v\+j!v\&j!v\En!v\to!v\Y!vS%<Q3^Q3u!v\O21!v\&o!v\_20!v\+n!v\&n!v\D22!v\s23!v\Y!vS%<Q3gQ3t!v\P5!v\%23!v\`4!v\'22!v\%22!v\E6!v\t7!v\Y!vS%<Q3oQ3s!v\P9!v\&7!v\`8!v\+6!v\&6!v\E:!v\t;!v\YoQ3sg01H9p!#M;c=Q2>Q1F!#GD%FQ1EO2O2g01IM!t'i!sN'O2S3{Q2=!s6'Q1M!%K_$3|O2S3}!tC$Je!tC]A!tC'g01L;S3~Q3O!#O]71!%QR$40O1S41O2S42O2S43!tP$MN!tPU!%IC911Q1xO1S44!#P$345!u',S4!$MD%NjS47!#mQ'45O2S48!s-&9Q2<Q47p,1Sg01P;S4:O2S4;!s=%!#PF+3YO2S4<!s='!#On-S4=!s='!#OP&3\O2S4>!s='!#Nx-S4?!s=&!#NW&g01Q?S4@O2S4A!sV$!#M_'3mO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4I!sz$9Q4H!~RPA!~R&?!~RW!w2%+02@!~R+>!~R&!%EHG!sf$f0O8S4JQ!~v8B!~vtC!~vX!vw&<Q4;Q4G!w$PE!w$&C!w$`D!w$+B!w$&!%;p,!v\;F!v\tG!v\Y!vS%<Q4<Q4F!v\PI!v\&G!v\`H!v\+F!v\&F!v\EJ!v\t!%9QX!vS&<Q4=Q4E!v\PM!v\&K!v\`L!v\+J!v\&J!v\EN!v\t!%8HX!vS&<Q4>Q4D!v\PQ!v\&O!v\`P!v\+N!v\&N!v\ER!v\tS!v\Y!vS%<Q4?Q4C!v\PU!v\&S!v\`T!v\+R!v\&R!v\EV!v\tW!v\Y!vS%<Q4AQ4B!v\PY!v\&W!v\`X!v\+V!v\&V!v\EZ!v\t[!v\YAQ4B!y`%!#?%A!ua$!%B@%1RGS4K!va$O!%B'$1S^S4L!uS&!%&|$4:!vm%!s=,!#Cn/!sB4F!sB>!#Cx,!sB4!#C},!sB3!#k['4@!sB%2U!s%$=!#D'+f1O2S4M!#j{$f2!s5%NQ3nO2S4O!#oO$f2O2S4Pg01TkS4Q!t,&^f4f3O4!w7%S4R!w@+000i274len'!wN$7i282P!s2%!v^&V7S4S!tu+!$6,'FO2S4TQ1L!w9%O2S4U!u/$g01WGS4V!w9,!uA-p!uA0WQ2=Q4NQ3rO2S4XQ!tg1!t_%!tY/XcS4Y!we53!vi$Y!w&5!s?1!#Gj-3!#ru&qO2S4Z!sK&Z!#mJ-q!z_'!zY3!s$,!}xP^!}x&\!}x`]!}x+[!}x&[!}xE_!}xt!%0pX!}>%[!y'%!{b+\!}99\!}9>\!}9>\!}9>\!}9>\!}9;4MQ4OQ4PQ!|]+a!|]1[!zt>Q!|J+\Q4TQ!|2&Q!|,%\!|,/4WQ4XQ!ssBY!v853!s?0!{d9\!{d3!{Y+]!{YT!vQ-]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1\!x$H]!x$5]!x$6\!x$E]!x$;]!x$;]!x$<^!x$P!#4YOb!#4Y%`!#4Y_a!#4Y'_!#4Y%_!#4YDc!#4Ys!%8cX!ys+_!{J9`!{J>`!{J>`!{J>`!{J>`!{JMe!{J1]!{JH`!{J5`!{J6]!{JE`!{J;`!{J;`!{J<a!{JR!vO-a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1^!wgHa!wg5a!wg6^!wgEa!wg;a!wg;a!wg<b!wgN!#41Of!#41%d!#41_e!#41'c!#41%c!#41Dg!#41sh!#41`c!{1>d!{1>d!{1>d!{1>d!{1Mi!{11_!{1Hd!{15d!{16_!{1Ed!{1;d!{1;d!{1<e!{1P!vM-e!wI>e!wI>e!wI>e!wIMj!wI1`!wIHe!wI5e!wI6`!wIEe!wI;e!wI;e!wI<f!wIL!#3ROj!#3R%h!#3R_i!#3R'g!#3R%g!#3RDk!#3Rsl!#3R`g!zk>h!zk>h!zk>h!zkMm!zk1a!zkHh!zk5h!zk6a!zkEh!zk;h!zk;h!zk<i!zkN!vK-i!w'>i!w'>i!w'Mn!w'1b!w'Hi!w'5i!w'6b!w'Ei!w';i!w';i!w'<j!w'J!~nPn!~n&l!~n`m!~n+k!~n&k!~nEo!~ns30!~nak!zM>l!zM>l!zML31!zM1c!zMHl!zM5l!zM6c!zMEl!zM;l!zM;l!zM<m!zML!vI-m!ve>m!veM2!ve1d!veHm!ve5m!ve6d!veEm!ve;m!ve;m!ve<n!veH!~2O32!~2%30!~2_31!~2+o!~2&o!~2D33!~2t4!~2ao!z/=30!z/M5!z/1e!z/G30!z/430!z/6e!z/D30!z/:30!z/:30!z/;31!z/J!vG-1!vGM6!vG1f!vGH1!vG51!vG6f!vGE1!vG;1!vG;1!vG<2!vGF!}NP6!}N&4!}N`5!}N'33!}N%33!}NE7!}Nt8!}N`33!yiM9!yi1g!yiH4!yi54!yi6g!yiE4!yi;4!yi;4!yi<5!yiFg01Z7!#3}&g01[Qg01[l!s8'!}Q$g01]>!s83^L!s\-_QQ2~g01`gS4hg01akg01boQ1<g01cUO2O1Q30Q4hO1O3!vD$g01db!sw%1g01f;!s2&!td%fIO3!uZ%!yj+5g01hUS4iQ1bg01ieS4jO5!sF-Q4j!sA%k5S4k!%9p&!sF+6Q!sa$Q!s\16!s\%Q4kO!$uJO3;!|l&9!|l`:!|l+8!|l&8!|lE<!|lt=!|lX!t_+8!vy89!vy-!w1%!&z95!u{$!vY&!s_';Q1KQ!&y?-27!$J-$lO1O2S4mQ1b!$MG'5!saA1;O1S4nO1S4oO1S4pO2S4qQ1b!$tX,!sE%rO2S4s!svD!s%%V!t_%tO1S4u!$nP%4v!s}1!sW0w!$LB&!s/$S4xO2S4y!t<G1Q3`O1S4z!$M0'2S4{!t98!$Md$8O1S4|!sT/}!t6I26O1S4~!s`-50!vH2uO1S5!s@$2!sz@!wq$!sN$3!sh-3dO2S54!s`@3c!s`'5!tJ12cO1S56O2S57!sh=2]O1S58O2S59!wU:2rO1S5:O1S5;!wS$5<O2S5=!s{;vO2S5>!ss;!&t~'S5?O2S5@!tj=3bO1S5AO2S5B!yA;!&g]&!$Rm32S5C!t%=5;O1S5DO2S5E!t%$MQ1!u]$F!sZ:!wQ%G!zp>1Q1Q!tP3H!st:2>O2S5I!tH'UO1S5J!sR:!vE%K!tH%!&~O71Q!&pp$!tD'L!&{f$5M!&{f$5N!t$;!sT$O!|%:!#3K$!sz'P!zC>!vj$QO2S5R!sr$z!z,>\!su%S!uq'1!s%R!'&S?!s$%S5T!ug;!zw$UQ1bp,1S!sK:4xO2S5V!v4-!y>%W!~sF!#3M/5X!#3{=R!u$-2S5Y!t[;rO2S5Z!z5>!so2[!tt@!&xY$S5\O2S5]!}Y;!vh-^O2S5_!sz;yO2S5`Q1bQ5L!tF>QO1S5aO2S5b!vt/!tS$c!t~Ac!tU%!}3$e!sc/!s8$f!xV;!u,$g!{?;[!vO/!#;X=5:!sI%i!tG/8O2S5j!tG;6O2S5kQ1bQ23!#=r-!s|-4w!s|%l!s|/!v<$m!%}A0!s$M!#BgO@!#Bg%>!#Bg_?!#Bg'=!#Bg%=O!#BgC!%ags3B!#Bg`=Q!#AS>>Q!#A0$!#@t3>Q!#@J$!#?w3>Q!#?P$!#?$3>Q!#>Y$!#>E3>Q!#>0$!#=|3>Q!#=g$!#=S3>Q!#=@$!#<o3>Q!#<d$!#<A3>Q!#<-$!#;W3>Q!#;D$!#;<3>Q!#;1$!#:_3>Q!#:T$!#:L3>Q!#:A$!#9c3>Q!#9X$!#983>Q!#8}9>Q!#8m$!#7m3>Q!#7b:>Q!#7W$!#7K3>Q!#7+$!#6_3>Q!#6T$!#6/3>Q!#5o$!#5L3>Q!#5A9>Q!#5-$!#4z3>Q!#4b$!#4V3>Q!#4K$!#4'3>Q!#3s$!#3g3>Q!#3\6>Q!#3L$!#3@^!t3-?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V<?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V;?!{V8?!{Vb!#;nO!%p%%3B!#;n_!%p%'3!%p%%3A!#;nD!%p%s3F!#;n`A!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x<B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x;B!~x8B!~xd!t1-C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;<C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;;C!{;8C!{;`!#;3O!%}f%3F!#;3_!%}f'3!%}f%3E!#;3D!%}fs3J!#;3`E!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~]<F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~];F!~]8F!~]b!t/-G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx<G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx;G!zx8G!zx^!#:UO!&2L%3J!#:U_!&2L'3!&2L%3I!#:UD!&2Ls3N!#:U`I!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B<J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B;J!~B8J!~B`!t,-K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]<K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z];K!z]8K!z]\!#9wO!&=r%3N!#9w_!&=r'3!&=r%3M!#9wD!&=rs3R!#9w`M!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#<N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#;N!~#8N!~#^!t'-O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB<O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB;O!zB8O!zBZ!#9AO!&I'%3R!#9A_!&I''3!&I'%3Q!#9AD!&I's3V!#9A`Q!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d<R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d;R!}d8R!}d\!t%-S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#<S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#;S!z#8S!z#X!#8cO!&TX%3V!#8c_!&TX'3!&TX%3U!#8cD!&TXs3Z!#8c`U!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I<V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I;V!}I8V!}IZ!t#-W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd<W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd;W!yd8W!ydV!#8,O\!#8,%Z!#8,_[!#8,'Y!#8,%Y!#8,D]!#8,s^!#8,`Y!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-<Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-;Z!}-8Z!}-X!s}-[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI<[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI;[!yI8[!yIT!#7OO`!#7O%^!#7O__!#7O']!#7O%]!#7ODa!#7Osb!#7O`]!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k<^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k;^!|k8^!|kV!s{-_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-<_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-;_!y-8_!y-R!#6qOd!#6q%b!#6q_c!#6q'a!#6q%a!#6qDe!#6qsf!#6q`a!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P<b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P;b!|P8b!|PT!sy-c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk<c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk;c!xk8c!xkP!#6;Oh!#6;%f!#6;_g!#6;'e!#6;%e!#6;Di!#6;sj!#6;`e!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5<f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|5;f!|58f!|5R!sw-g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP<g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP;g!xP8g!xPN!#5]Ol!#5]%j!#5]_k!#5]'i!#5]%i!#5]Dm!#5]sn!#5]`i!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r<j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r;j!{r8j!{rP!su-k!x5;k!x5;k!x5;k!x5;k!x5;k!x5<k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x5;k!x58k!x5L!#5#N40!#5#%n!#5#_o!#5#'m!#5#%m!#5#C41!#5#r42!#5#`m!{W;n!{W;n!{W;n!{W;n!{W;n!{W<n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W;n!{W8n!{WN!ss-o!wr;o!wr;o!wr;o!wr;o!wr<o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr;o!wr8o!wrJ!#4IO4!#4I$42!#4I^43!#4I&41!#4I$41!#4ID5!#4Is6!#4I_41!{<:42!{<:42!{<:42!{<:42!{<;42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<:42!{<742!{<L!sq-3!wW;3!wW;3!wW;3!wW<3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW;3!wW83!wWH!#3kO8!#3k%6!#3k_7!#3k'5!#3k%5!#3kD9!#3ks:!#3k`5!zy;6!zy;6!zy;6!zy<6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy;6!zy86!zyJ!so-7!w<;7!w<;7!w<<7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<;7!w<87!w<F!#35O<!#35%:!#35_;!#35'9!#35%9!#35D=!#35s>!#35`9!z^;:!z^;:!z^<:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^;:!z^8:!z^H!sm-;!vy;;!vy<;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy;;!vy8;!vyD!~WP!%y[%4!%y[_4!%y['4!%y[%4!%y[D4!%y[s4!%y[`4=!zC;!%t~;4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~:4!%t~74!%t~D!sk0!%p-;4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-:4!%p-74!%p-B!}yP!%of%4!%of_4!%of'4!%of%4!%ofD4!%ofs4!%of`4A!z$<!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k6:4!%k674!%k6B!si0!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=:4!%f=74!%f=@!}BP!%eu%4!%eu_4!%eu'4!%eu%4!%euD4!%eus4!%eu`4E!yd;!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD:4!%aD74!%aD@!sg0!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K:4!%\K74!%\K>!|cP!%\'%4!%\'_4!%\''4!%\'%4!%\'D4!%\'s4!%\'`4I!yI;!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR:4!%WR74!%WR>!se0!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY:4!%RY74!%RY<!|,P!%R9%4!%R9_4!%R9'4!%R9%4!%R9D4!%R9s4!%R9`4M!y-;!%M`:4!%M`:4!%M`:4!%M`:4!%M`:4!%M`:4!%M`74!%M`<!sc0!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg:4!%Hg74!%Hg:!{OP!%HG%4!%HG_4!%HG'4!%HG%4!%HGD4!%HGs4!%HG`4Q!xk;!%Cn:4!%Cn:4!%Cn:4!%Cn:4!%Cn:4!%Cn74!%Cn:!sa0!%>u:4!%>u:4!%>u:4!%>u:4!%>u:4!%>u74!%>u8!zqP!%>U%4!%>U_4!%>U'4!%>U%4!%>UD4!%>Us4!%>U`4U!xP;!%9|:4!%9|:4!%9|:4!%9|:4!%9|74!%9|8!s_0!%5':4!%5':4!%5':4!%5':4!%5'74!%5'6!z;P!%4c%4!%4c_4!%4c'4!%4c%4!%4cD4!%4cs4!%4c`4Y!x5;!%02:4!%02:4!%02:4!%0274!%026!s]0!%'9:4!%'9:4!%'9:4!%'974!%'94!y]P!%&q%4!%&q_4!%&q'4!%&q%4!%&qD4!%&qs4!%&q`4]!wr;!$~@:4!$~@:4!$~@74!$~@4!s[0!$yG:4!$yG:4!$yG74!$yG2!y#P!$y#%4!$y#_4!$y#'4!$y#%4!$y#D4!$y#s4!$y#`4a!wW;!$tN:4!$tN74!$tN2!sY0!$oU:4!$oU74!$oU0!xIP!$o5%4!$o5_4!$o5'4!$o5%4!$o5D4!$o5s4!$o5`4e!w<;!$j\74!$j\0!sW0!$ec74!$ec-!wkP!$eC%4!$eC_4!$eC'4!$eC%4!$eCD4!$eCs4!$eC`4i!vy8!$`j-g01lA!v+'g01mT!vEC!+_I3!vR%!+b8$O!u8$2Ug01nhS5np,1S!'4y%oQ2>O3g01oH!sp&3HWF!xz%2=!'$%%4oO1S5pO!-d0-2Q2=!s5,!'+$3!s%$5p!''3+q!s,%r!wv$2g020W!t?;3O!-`A-2Q2@!s5,!+bs,9O1S5sO2S5t!sy&1f!sy72>Q3l!sm%3l!sf-:O1S5uO2S5!v$$w!si$34S5x!w3^Q1[!-'k'1lg024KS5yg024gS5zg025RS5{!sL-!uV&>!up'O2S5|g025jS5}!{1&5{Q2kQ2@g026nS5~Q1[Q2>g027PS60!{Y$>O2S6!-,6+!ve'!sD%!t%,62O<Q30g027jS63O1g028VS64Q!s3&96S65Q2U!s3%TS66!s3':2S67g02:VS68!s;';AS69g02;`S6:Q6:g02<@S6;g02<`S6<!/#S$=KS6=!tu,>g02=nS6?Q!s<%!tm-@O4g02>US6AO7g02?5Q!t;&Q6;O2S6Bg02?Wf0f2!uR$|g02@IS6CO2S6D!{L$!s9$if0f2O2Q6CO3dg02AU!tM%f1O3O4S6Ei294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q5|f0i2<7__arith!s<$<O4i2=7liafas!sO%=Q1lQ5yQ5zQ5{!wT,ZQ1bO1S6!zS$@!wd+1~O2S6GQ!xW4Q5~!x952Q6FQ1~!xB'!sb$H!x=$!x'$Q!x3&Q!x-&Q!x%&Q67!vb,9Q!wm$Q6;Q!wc$Q6@Q!wN,!sy$IO4Q6AO7Q6BQ6E!v>%!v2%!v%&6Gf0!uv'!uk%O@g02B4S6Jg02C;S6Kg02CWS6L!w<$UO2S6MQ1[g02D7Q45!|b%2sp!|g1O6S6Ng02EJS6O!s`%Q2>Q2>O4S6PO4Q6KQ6M!v7+6NQ6PO4S6QO2Q46Q!+jIY5!'Xi%5!'Xi_5!'Xi'5!'Xi%5!'XiD5!'Xis5!'XiY!+i}[5:!v\&8!v\`9!v\+7!v\&7!v\E;!v\t<!v\Y!+i}[5>!v\&<!v\`=!v\+;!v\&;!v\E?!v\t@!v\Y!+i}[5B!v\&@!v\`A!v\+?!v\&?!v\EC!v\tD!v\Y!+i}[5F!v\&D!v\`E!v\+C!v\&C!v\EG!v\tH!v\Y!+i}[5J!v\&H!v\`I!v\+G!v\&G!v\EK!v\tL!v\Y!+i}[5N!v\&L!v\`M!v\+K!v\&K!v\EO!v\tP!v\YAQ4Bg02HY!uA$!uc++05Lp+04m!#P',5MQ23Q!,Ks&5L!,ZQ$49N!vj$!sa/Mp+04n!sa/N!'NF&!#HK$RQ1b!'of'!sl$:a!v8'!s>+!w8&1S!,[j$5NO1p+04FO7!vf-Q!,VA-5AO2S6S!$E^'g02UHQ2UQ6R!wD$iQ1?Q64!/,S$6TO1S6Ug02XkS6V!sw&QQ1nf0O1Q1bO4g02YkS6WQ6Tg04;jS6X!u/02O2S6YO3i2>1z!vt$>f1p,1Sg04<gS6Z!tU$1O6Q1iQ6UQ!t4+P!/IP'!t6$Q6YO3g02\mS6[g02]NS6\g02^VS6]!tg'g02_\S6^p+05Sg02``S6_!yq$~Q2!-xA$!s0$Q1T!s9'!,6p%!s=%!w|%PO1!s6'!vT'30Q2UO1O3S6`!/Gi&g02a=S6a!s0$bDS6bg02cGS6cO4S6dO3S6eg02dKS6fg02hkS6gg02f[S6hg02eSS6iQ!/c|9!s%Q6FO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72g02gcS73Q!,B@$S74Q1fO2S75Q1t!tl$[O1Q73Q2>O1O4S76Q2~Q!x#$j3S77Q32g02mg!sI'!sQ/8!sQ%Q6fQ6gQ6hQ72Q73Q1yO1O2!t5&9!t5::!sb&77Q6Cg02k;!t07;!t0,72Q22Q1^Q!wZ/!u[%<O1S7=O1S7>O1S7?O4S7@!tj-iQ!sI%AQ5<Q1bQ72O4S7B!u_'4=HS7Cg03D?S7DQ!sM%4pO3S7EQ7D!tH$>Q5dO3S7FO2S7G!td-AQ1!|]$6gQ7!uj'HO4S7I!uW'C!sj$H!u~$!'cP$!,_j$7JO3S7KQ!sz%L!sz-H!vR:M!sy'!v52>!tO$!v5$!ux%NO1S7OO4S7P!tT0!wl&OQ73Q5A!wl-QQ1tQ!t_%R!t_&S!t2-Q!t_:T!t_3!uc&OQ5AQ5QO3S7U!su&V!su-!sE$!wN+WQ30Q6\!}r$7XO3S7YO3S7ZO3S7[O3S7\O3S7]O3S7^O3S7_O3S7`O3S7aO3S7bO3S7cO3S7!wg$eO3S7fO3S7gg032XS7h!#4&&p,1SQ3UQ23p+02b!#V^$p-0Q2U!#UP2g02KAS7iQ2Uf!|D$jQ!#Z]+K_S7k!#U_6g02LCS7l!#U{8!#V:?>g02MmS7mg02NTS7nQ2UQ13O2S7o!#VD%S7pg033mS7q!sp7f3O6S7rO7S7sQ3?Q6:O1Q7pO8!#V|:i2?4__x1pB012?i2@4__p!s4%@S7t!v7&2!#a/%f0O2S7u!v+%v!s:&!s3$w!#=D,?!s+$@S7xf0Q3Wp,1Sp+03eO3!#X5$i2A;!#['%_de!#[g$AS7y!#[2%!#Yv`>!#Yv+3UO2S7z!#YvB!+{8%UO2!#Y~&!#Y|$S7{!y4+!s%%!v%$!y=634QS7|!tM$!tz%f1Q!s6%!s+&!yY$2O2S7}f2!sK'O4!s2/O4S7~!uZ+!yq;34oS80!uv8!z0:!y>:4O6S8!vjAg02ogS82!u8$oQ7zO3S83Q7m!#]u&tO2S84!v}&O7!tPR5O6S85!x<A!t=$g02MJS86!v~$!tH%eO2S87Q10Q40O1O3S88!tU+O7!{_,k!vHO!ynA!#e0'2!s%O!'t`Q5!/xL7!s$OS89O2S8:!vV$35SS8;!x-$!#3Q$wO2S8<!uC&45O2S8=O3S8>!#3d&8?!wu;6O6S8@O7S8A!v~+!x&EQ!w}%!wr&t!wr%B!wr'8!#4F<!#4>&B4__x!#I]$B!#4D$i2C4__p!s:%Ci2D4__p3!s4$D!}`2g0366S8CQ2<f!,v:%f0!~u%8D!z~$O2Q2<f3Q2=Q8DQ4!#J|%!#5F%89Q1Lf2!vG&EO2S8Ff!s2$G!,32&!ss&H!#om+!u[$2S8IO2!#5i'!#5o0B!#5u$!s+$C!s+$Df0Q4!tS$3~p,1SO2S8JQ3T!#fR&Sp+03Ap+03IO7!#4Q,AS8K!#63%!#4E4Q!#:M+!{XX7o!x-$!~]'!#n/%2O2S8LO3S8M!yJ+N!xwBMQ6?Q83!#3/+!xb@Q!#9f&f0!wv%!tB%OO2S8PQ2@Q8OQ8D!#Ok$112?f0!#KE$!v6/O:Q2XQ6TQ6TQ2<!#Ky2R!/}u$g031TS8QQ!#KO$TQ!#KJUQO1Q!#K1+Q6aO3Q6bQ6cO4S8RQ75O2!y~%!#sQ'O4Q6WQ6Tf0O2S8S!#yA+2ZMS8Tf0O1Q8QQ8R!#BA'2O3S8UO2i2E2bs!vC$EO2eQ!#Mf+Q6dQ76O4eQ6[Q6\Q6eQ78Q7fQ61!t+%Q8!sJ%!sx'S8VQ8VO3eS8W!sn38!sn1:Q7eQ!#Au41z!#Au$7yQ7{Q!zE~!zE81yO2S8XO3S8Y!zE+Z!zEBY!zEa!tB%[O2S8\!zE$[!zEi!x\'9!yA7!y7$8U!#X7%!xe7:!wu1;Q7dQ!xC5;O4eS8]!sO-@Q7cg02nYS8^!sQ+!#Xc-PO1!s0,f3g02VBS8_Q!#T-0U!yw&!{u+f0O!#73$>!y%H!xjBg030JS8`Q!#G#'!w|AS8a!tb+f0!tZ%1!s>$bf0!ts&RO1!wm1Q5n!uI-!#7p$2LQ1vQ2kQ1^O1S8cO2O2S8dO2g0311S8e!sX-8d!{dI!#?tO7p!{~D6?!#<M/1W!+I6%!{u%f!#A?-!t2l:!t2-O7!#=VB!|S&7uQ!,cA$BO2S8g!#<O$7wQ2@f1Q5v!|S&!#;l'!wp/p+05HO2!|d03O6O8!|hN!x%$hQ22!|k%^!|f'!#5q%!#6r/?O2O3!|}>@!|}1BQ7bQ!|O-!$~x'!#=L%1@Q!|A$!#9F$!zW&p,1S!|548aQ8b!#3K6Q!$2~&!zV2bO1S8i!zV%jO2Q8e!sM$8j!zK~!zK;!#Cr41q!#Cr$k!zN+lO7S8m!zQs<O3S8n!zO+S8o!zRN=Q8D!-<'$8pO2S8q!zV/!w6%5!sD$r!w,%s!zd1!#R7+!z^4S8t!zaPAO2S8uQ5<!za%b!za9hO3S8v!z\>B!z\1GQ7a!z>18CQ2=Q4qf0!$9#$5fQ5U!#jo'>!#X\/!yW7!#R,$}f!#TD'O4!yiC!#Qe9!yfA2!s+$!#L%$oQ!#Kk$w!s-&xQ7m!#L?&!0Ig%2S8y!#8n'!t#Fy!#R+%z!zu$w!#>Q+!#PHu8:!t30Q81!t6-!v;f!#AH%SO2S8{O3S8|!#OF&p!#Di$}!tN$!v>R!si%5dO2S8~O3S90!#Be+!t0+!zm$3S91!#8_,!}5C!s+$!#O1%!z#,!zV%1KQ1Lf0!#N/$9!#N7%93f!-F8'f1!#N/$94Q9!#Nh41!sW$O2f3O2!sx02!v=%95!v2$!sE$!su%3!uX%96Q1KQ95!uG%2!#NxBf0Q43p!$62&f!~b$IO5!#7[/6RQ!#pB,!t[+!#HV%AO2S97!t\$!s<-2O2S98!#s^$99!ts'Q98!tt&:!s4$7!tt+!~]4G!~]1IQ7`!#:;-1YQ1bQ1hQ1hp+05L!~y%Q1hQ!#CM'1h!#:7,!$:w%hO2Q5nQ1hQ!#9^%!s1%g03K[S9;p!$F;'9<!-Rl%2UQ1vQ2>O3S9=O1!#;<+Q1K!#:`%!0Tk$!s^&>O2Q5o!#xB+S9?g03L<S9@!sL-A!$Bw&!s4$B!#bs'!sa$S9CQ2@Q5o!sE$!x0'S9Dg03LcS9E!so-FQ2@!to&!yW%!s4$5o!#5i%o!s?$!si,Gg03MJS9H!si-IQ9=!u`&9>!u`$!sT'Jg03N0S9K!sT-L!sT,5o!y'$!sU+M!sf$U!tD$Uf5Q60g03NVS9Ng03O<S9O!ui'O2Q9BeO1S9P!#B2-!sA%S9Q!#c21!#c8/!s%&~Q63g036PS9Rg037<S9S!#Xu$7eS9T!w~$bO2S9UQ!s?$Q!s:&`O2S9V!s:1!$GT&S9Wg03QES9X!sq%Q!#7@$!uo$Y!sT'[O2S9ZO3S9[O3S9\!#w?$38NS9]O2S9^!tk%Q9RQ!ta'O]S9_!s1%PF!s-&g!#8=&9`Q9UO3S9a!td'!{1$9`Q9VO3S9b!t{1^O2S9cQ!tK%dO3O3Q9]O2!tC2!sk-!s]%aO2S9eO3S9f!sH:_O2S9gO3S9hQ!t#?e!s/'gQ!us%!sM$S9i!sP'i!sY4!tA+!w?+h!uK1!sg$j!uK&k!#W$%!tL8a!tU4bQ!sX8^!#>0&!#Wx&!#X$+!#>@0!s+4!#io&4!#ic%4O2S9lO4S9mf4!#ih,4!#j1/3O2S9n!sG/S9oO4!#j]2}!sH1p!s5/!#?gD!#jj;RWS9q!#<nT!#<_%!{G$rQ8`Q6!#dm&O6S9s!#dLH!#@N$20O2S9tQ8`!#<I$g03S;S9u!wj$rQ7oO3!sP'rO2S9v!#N:+8!#@:B!#?A]>!#BH$9wQ7mQ9t!#>xM9t!#B8$9xQ7mQ!#g~'!#B8D!t&@9v!w,0!upZ!#w9X!uy0S9y!txB!un%!#o{D8@!soH!#o=N!#rvg!{&$z!tjBw!u[J!t2:8O6S9{!t2H!#r5e!#o9<9O6S9|!t#\9y!t#;:O6S9}!#I]-oO8!s$/!#GIFi2F4__x!#Bk$Fi2G4__x4!s4$G!#Ge%B012C!s+$Di2H4__p!sF%Hi2I4__p5!s4$I!#>R>9=g03S^S9~!#?x%:!0Bc%f3!#C3'f1O2f4!#B}+!#FM,EQ45!#Gx13UO2S:1Q8EO2O2!ss&5!#D<$:!#Hf$!$#4&5O2S:3!s`&5!s`&4!#qO,7Q2=Q:4!#qO+!#r&$9!#IQ+5!#JC$:!s-'6!sd-:!sd$6!#r586!#JK%S:7f<!sB+2>f8O2S:8f>!s:/7O2S:9Q2@f7Q!#Uc$!#J@1!s+A!#J^0F!s+$G!#rd4!s+$H!s+$If0Q3W!#rs'Q4!td$:!#Fo%!s4%;Q8Jf!#KN,4f9f[f_p+03Ip+03Mp+03Qp+03mO@!#Kc-i2J2H!$$y$J!s+$3i2K1q!s1$Ki2L2H!$'/$Li2M2H!#X&$Mi2N2H!#]/$N!sa%i2O1H!s1$O!#_yMuQ1X!#X3?!#X_$HO2S:<!#_q?I!#L\0LQ7_!#X;61KQ1hQ7JO2S:=!#XF,!s>%1tO2S:!#If%012>g04>PS:?!vv%1SQ5f!s,$4:!s,&fI!#oR~7m!#ia+S:@!sVD!#o9Yf0O2S:A!#Ja$!#o,BS:!#N'%!v2'O2S:CQ2!#N[%!#LX$4:O2S:!sp$e!vAJ:@!t~E:A!tf=Q:CeS:E!#m~d!#sd'8~O3S:FQ7m!vt,!vrF!$#?%5dO2!vk$!u%>!z:%:DO2eS:GO<!#V#A!{m$H!z|$Q!#Ui&!#U^$:H!#5@%!|$6L!|$1MQ7^!#wi4!x;$!#wj0:B!#t`H:<!#tXVM!#tX3]Q!#tA/PQ7\!}x1!tZ>SQ1nf1!#3N<!$K`'!#3I,!~@%!#Xa,!{#%!$L5+!s/+f0!#Xk%!s@,!#u@'!sI+!#l08!tH,1S:I!xk05!/sY+!#YB'!s7-!#l#~!#l#:!#|F03dO2S:JO3S:K!{k$!#l,':L!#@]1!#k'M!$0D$!t%$M!#k5$:NO2Q!#jm2!$RL++03Q!#rR7!|;1!#9eFh!#Zk$!#9eBOO2S:O!#9e?P!z}1SQ7[!#9e:cQ6S!,/=$:P!#9p%Q!#9p0:P!#9p%R!#9p+Q:?Q6!#9j&!,FQ-!#9o&5!$&C~!$&C45AO2S:SO3S:T!xu+U!soA:TQ6?Q:K!#:0T!#6A%!tB$VO2S:WQ2@Q:VQ:M!#:<+Q!|_1S:X!#C&&!vL'6SO2Q2@!wG$!$X],4@!#6%%fIQ:EQ!#6xE!ze$Y!#6x7Y!#6x<S!y;1TQ7Z!#6x,!$Vg,dQ6Sp+02N!xB&7tQ!$Fm$f!{m23!#3H/!sS%!$F`e:J!#:}A!$FU&d!$FU2!#bF1!x1$!zO6~!#rvY!#O+:!uLB!#4^%!#T#E5!soH!#T#O!$@`I!t%&!$@ML!s+$!#p:&B!#OS+!wC3!$@0,:M!$?~2:M!#MU,!$?_,dO2Q!$?L[!$a/,Q3_!$g,$!zv-2m!$?S5Q:X!$5#OQ!$5#XT!#?M3Y!#?M0VQ7X!#7`9!}V+5!~]$Z!#7[,6S!#7P,!%3Ya!%+x&`!~-&!%,t1`O!%,l0M!1;i$:[O2S:\!%,tK1`Q:[!#q{%!sb%]!%,tn!sy%^!#3MB:\!%,t2!uk1`Q!%0T&:[!%-p$:_!uY:!uF$:]!%0E&!%0:c:^!uD$!%0/C:_!%0/4Q6JQ6Q!%/$&`!%-{&O2!$%y2!$%|<!#jV/2!s6&9nf3!#ib,:`O4!$&K-S:a!$&Nwz!#Q//!#4uGy!#6i+!$%l|;!v2$t!#h^$:b!#?m'cQ85O7S:d!$&$e!#A#+QO2O3S:eQ!$%gL!$%N$!#AW'!#7|QF!#8&%!yD/!#4;$94!#4&&:Mf1O!#]T23!#]T'ff4O2S:g!#4s'f2!u?$!#_z&96!s:&AO!$$iD!#]1$!$$o&!$PK%!#L`+2p+03JO6!#7|-i2P2A!$_j$P!#B1AOO2S:h!tl$!#B12h!tn+!#7v3V!#7v0!$fg'!$$h-!$u?'p,1Sf1Q!$6<J:O!tF%!#J=-!$5w?WO4eg039:S:i!t`%O2O6!s$Cg039[S:j!sq/!$ia%6Q7gO3O4S:keQ:kg03:b!t#$!tF'RQ8RO3!sU'W!s/'!$j$&!$jS+!$je'!$k:&!$k}+!sJ+!$lj'!$m?&!$mw+!$nM&!$o8&Q!$oc'!se,!$p}'!$qj&76!wT'!#y#2!s$5S:lf0O4Q!u}+RQ8RQ:lO4S:meQ:mg03<0S:nQ!$}e$!$}b$U!1@C&eQ1lO3O2S:oQ1o!,ge%!sO7p!sO+pQ1uO3S:q!sR52pO2S:rQ1}O3S:s!ss<~!ss+tQ24O3S:u!sR;28!sR+vQ2;O3S:wQ5yO2S:xO2S:!s0$zO2p+05MQ:nQ:qQ:zp+05L!s4$sQ:yp+05K!s4$uQ:!%-U%:nQ!so$p+05IQ1lO4!s$'!tX,:oQ1nQ!$W1'U!$W1VRO!$W1<:{Q7!|6$!w>/:p!tC&:{Q73Q1tO1S:|!sL4r!sL,6hQ79Q:|O2S:}!sO4t!su-4!sD4v!sm15!sm&~!sO&5y!#3E$O2O2S;0eQ;0eg03<KQ:{!xa&~Q6L!#|R$=SS;1O2S;2Q!%Eo$;1Q1eQ7AO4Q2~Q!s=0pQ:|!s=6vQ:}!s=6~Q74!s=528Q:~O4Q30Q;2!|:/S;!s'$4eQ;4Q:nQ2<Q3T!#e/'!$gSR!s%~!s%&5!,]hCS;5!sIC!s$CS;6O1S;7O2S;8!#;>%!$7Q&1TO2S;9Q2@Q1TQ!sJ%:O2S;!1J3$<Q3{!v]$!{F&:[O2S;<O2S;=!sn0!{Y%SO!xt$>Q2@!s8,Q1MQ;5O1S;?O2S;@O2S;A!t+'_!sQ$!#JD&!tN%BO2S;C!~I%;DO2S;EO2S;FO2Q:nQ3TQ;8!#U;2!$u&'h!#U66!$yD8!#a;]rQ8lO7S;G!$,rIo!#I\+!uY%H!#BW&;I!#@lG!#@`'<f1Q8pO2S;J!$M+$!sv%K!#?f3@f0Q3T!v5:O!|'$;;Q;F!s/$9Q;:!vIy!#D]@=!#GL07rO7S;L!vsI!$+x$8|!#US'!vePQ2=Q45f0O!-yT$;M!{v'Lf1!$Es$;NO2!vt9R!#CP$+03l!z+~!z+/!#bJF!#h$&O7S;O!vaI8|Q6?Q!zK+!zHU2=f0!/g:&;PQ2@Q;N!zP$!vW8!w9$!vZ$O2S;Q!vd;!z[&=Q;E!~N${Q;<!~N3}!#Ug'+03M!wL~!wLR!#ld%|O2!#O34!#3%E!#UT'!wQ[|!#LG$@f1Q:[!z~;{!v[>!wC&AQ;D!s/$>Q;@!wC2!#8&'UO1Q2BO2!s5,p+05K!#7$~!#7$-f!vzQ!#6}%?!wa,!#6wTg!v{';?!{J=!#;T'UO1!v;B!w4&CQ5y!{Q$_Q;B!#i6@T!v|~!v|/:LO7S;R!w#+!#:FV:NO2S;SQ!#:<:_!uP?O4!#Hi3!#?S&g03>[S;T!#Hk%V!#HkVSO!#Hk<;UQ71O2S;V!#_-$;VQ;7!#V0'!#A$&;TQ;UQ7<O2S;W!sO&W!sO>=O2S;X!sO&X!}U$!sO9>O2S;Y!sO&Y!zp%!sO8!v}$Z!sO&Z!tI'!#I/0[eQ;[eg03?_Q;!#I&'iQ2UO2S;\Q6O!#aO%71Q;7O4S;]Q2~Q!s@0<!s@&^!s@4=Q:[O4S;_!s@4>Q;?O4S;`!s@4N!st&aQ30Q;\O1S;b!#I7-cO2S;deQ;!$q{%eQ5yeg03@h!x^&W!x^WT!x^=Q;bO2S;eeQ;eQ:ng03B1S;f!#S[%V!tD&X!tDWU!y|?gQ6Og03C9S;hQ2|Q7DQ!%I5$7JO3S;iQ32O4S;jO4S;kQ2<Q!tb-!sc$Q!s^,9!s^,l!s^&mO4S;n!s^?F!sP&oO4S;p!sP?E!sP&qO4S;r!sP?K!sP&sO4S;t!sP?R!sP&uO4S;v!sP?U!sP&wO4S;x!v$B2Q1yQ5\O3S;yQ6CO4S;zO4S;{!#Jn%|O2S;}O2S;~O2S<0O2S<1O2S<2!#J}$!#7g%:O!$`|&29!#zR$8rO2g03HHQ3jO1S<3!sQ&3kO2S<4g03HmS<5!2,7'<6!sr'!#ao%2>!s?&7!s?'9!#at0S<8g03I^S<9Q1e!%I:$<:!#y-%1eO2S<;!so'fO!%{]'!sz$<!so1=!sN'!s\$>Q5yg03JFS<?!t$%f1O3pB0000i2Q2HapB012QS<@Q!sS$Q<7!#7Y,QS<Ag03Jj!#SL$vO2S<BQ!03H$!$^J%Q9C!tO1CQ!u;%3PO2S<DQ!u0+3P!u0+!$,j$!s\/E!tM'!tu$3P!tu,!to'F!sH&!ss&!sh/!sF$G!tF&5uO2S<H!tF,5u!tF+5v!tF3I!tF05u!tF5J!tF0!sh0!sF$K!tF&4!yb$L!tF,4!&$O+4!#gT1S<M!tF041!tF5N!tF0!sh0!sF$OQ<5!w]%!xu$PQ3TQ!yw+1h!t?3Q!v='sO2S<R!v=-s!v=,t!s\3S!v=1s!tu5T!v=1t!tu3U!tF&2AO2S<V!tF,2A!tF+2B!tF3W!tF02A!tF5X!tF0!sh0!sF$YQ<5Q!-:q&<Z!tn'LO2!vD,5M!tF3[Q<5Q!2:e&<\!vl'zO2S<]!v}-{!s_3^!$O72!#tXF3Q!#tC%!$_I1!#te-<_!s5/O4S<`!#CbC!s=9!#SZF!$\$&8LO3S<a!#TM&!#tDA!t$G6Q2!%#w'!2<o&O3S<b!t24pO8S<c!$_<D!$Vc<85!$VH^8@!#J}J!vS/7oQ84O3S<d!#[#&<eO8O8S<f!#ttUB012C!$Uz3!z:%Kf2!%/g$!{0,f2O2S<!-XD%S<h!s/%Q2<Q8Ff4O!$SE,4O2f6O2S<i!su,3!$-f%!{81j!|^-!#u/5!s+$C!$Rz&p!$RY&Q29fAp+03_p+04;O8!#IP$i2R8__sat25!$-G$Ri2S!s8'!sJ%Si2T!s8'!vC%Ti2U!s8&6!#~t$Ui2V!s8'!$IC$Vi2W!s8'!$@5$Wi2X!s8'!#Jv$Xi2Y!s8'!$#\$Yi2Z!s8'!$x{$Zi2[!s8'!#w;$[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8&7!u&%_i2`!s8'!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c4cstr!s4$cQ9;!#?E+k!$x&,g!$Zl$<lO1S<m!$G>&!$[w'gQ29!$y&$!sd+n!$x',<oQ9@!sA,pQ<!#K2,<n!#7G$<n!sE$!y6'S<qQ9E!s[,rQ2@!tV&2S<s!sf$!s7$!sf%=Q<n!$wl0<tQ9H!sf,uQ<l!u-'9!$wf-<vQ9K!sN,w!sN,<nQ23!sN,x!s_$!s=%UQ9<Q9?Q9AQ9DQ9FQ9GQ9IQ9JQ9LQ!$x10Q9PQ9Qf=Q60Q9NQ!$x,%!u`$Q<<eS<yO1S<zQ2<Q:8Q2@f8!tX&{O2S<|!$<k-!}Z-!s%%!$x,%T;S<}!$sv,!s/%c!$tp3jO3S<~!$sT&\O2S=0!#JX%!$sA+[!$s8,!s/$<~!s/&=0Q9X!sA$YQ9WO3S=1O3O3S=2O!$s]&O2!#:0&!$sHM5Q9lO4f5!#:,,=3f5!#:G+!s@-!#:f4!sq2!$sm$5O2S=4!s{35!s{+!sV-!$1;&!sP06!#Uk%!#;IX!$rqJ!$rf,Q!$ra+!$r\$EO2S=7!$rl'1OO2S=8!$rlM!#jNV!$oc%v!#9R&=9Q9z!#;'E!u}:!$viU<b!$v^2=:!vkI<a!vk3<bQ7oO3S=;Q9vO3S=<!v[L!t8@=8!$tKO!#>A:!$ovBx!#k</S==!#>nJ!$5;17JO2O!%BM$!%A,&S=>!$nYP!#>t,Gi2d4__x!$n%$d!#?0?!s%$!$mv'2!#8}&vf!$mY%!#6[&Q<iQ<lQ!$nQ'=?!#9o&Kf4Q22O!sa+gf3!#?A%=@!sd+:!$lk,4!#mE%Q!$mz&!#Sb'!#?^-!s+8!#?g6!$k{$d!#?s2TQ2@f;!#7O$=Af5f;f4p,1Sf<f:f2fAflp+04:O!#bJ$!#bP%!s+$Ji2e2H!#>L$ei2f2r!#=V$fi2g2q!s2%gi2h2H!#>:$hi2i2H!#>X$ii2j2H!#>v$j!sh'k2H!#?T$k!s+$!#=n$K!s+$L!s+$M!s+$!$l1%!s+$!/$Y%!#Bx&Q8QQ;gQ75O2S=B!$Jl'=Q1KQ=B!v_,O2eg03EES=CQ;gQ;iO2eQ2|p-0g03FJS=D!#Xu%;jO3g03FgS=E!#Y>,g03GkS=F!sL-S=GO4Q!sv%=GO2n010!s#$20101eQ;keQ:nQ;nQ<!#Y3,1|!tn+1{!tn,Q<3Q<4Q<6Q<8Q<:Q<=Q<@Q<AQ<BQ<CQ<DQ<EQ<FQ<GQ<HQ<IQ<JQ<KQ<LQ<MQ<NQ<OQ<PQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ<XQ<YQ<ZQ<[Q<\Q!#NFD!#MU~!#MU+XO3S=H!#462!#LD/!#J6w1y!#@M$!#Ix&!#I<Z1{f1!#I<4!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cQ9;!#T7'=IQ!#FZ'1z!#FZ+1{!%@^%!sN'J!#FZ,=KQ9@!sA,L!#FZ/=J!#FZ$=J!#FZ0=MQ9E!s[,NQ!#FO-!s[%=Q=J!#FO0=OQ9H!s[,P!#F#+1{!#FO-=QQ9K!sN,R!sN,=JQ1z!sN,S!s_$!s=$!#FOTQ<zQ!#Et;!%9D1j!#E`2=0O3S=T!%:x-!#Df+S=U!#DiK3Q9nO4!#Wp/=Vf3Q<_!$M\1=W!#tYY=9!$K?$=X!#A<Y!#@NJ=HQ8`Q!#@2M!#W?:@Q!#>i/=>O8S=Y!$KlW!~f9<Q<gf3O2S=ZQ!#=@-3!~v$!#=@+2!%+s$S=[!#=@'2<f6Q2=Q:1!#==03!#7l+S=!/qu%S=]!#=7E!#='/=Af;!#<u%2fA!#<q$8S=!~b%!#<t/!s+$e!s+$!&ax$g!s+$!&aM$i!s+$j!sJ-!#<Jc9O2S=_!#<J1_!#<J/!#;M%;l!#<E'Q!#<@+mO3Q!#<;/Q!#<6+mO3S=`!#<6+`!#<65n!#<6$pQ<1!$vo1!$qj&5f!wE&aO!$n]'n!vs$a!$:k;jO3S=!#6H$!#~nh!$:OJ!$}H%n!$&HV;J!z3&1!$}V%!#DJ-!#~~/T!u^0c!u^/O4!$tI2!xb52O2S=d!#7k%!xb'd!tC,!xb,7F!xb7o!xb>oO3S=e!xb,e!xb6p!xb%rQ<0!#Ar+5U!tZ%4q!#Aj$!wvb!$;RO!%[=+!wvP!$;A'KQ;N!%Wr%!ww9!$;?+nO!$-En!$:NK}!zU^P!y9&;N!%[,$!zV<!$:8,!u]2!#4&8AO2S=f!vW&!zF'f!t3,!zF-E!zF7q!zF>qO3S=g!zF,g!zF6r!zF%tQ;~!zF,:>!tZ%:=!#I2S!#Hr$!#I8:!#I2~!#I2A9y!#HR~Q2UQ<g!#HCeh!/B<$!#HC~!#HCC!#yI+=h!#HD'!s;%!#HE'!%a}$!sP-i!#HF-jQ!%`z&!sB$k!#HG0i!#HG%i!#HG1lQ!%`g&!s\$m!#HH0i!#HH%i!#HH1nQ!%`Z&!s\$o!#HI,h!#HI/pQ!%`U&!sO$q!#HJ,ip!%`U-=r!%dt%=!sD$!#HKm!#Gd,!#FsD!#FT~!#ci,!#FT6!#Ein!#E_,f3Q!#EF,!#DqNQ!#DV~!#DVJHO2S=s!#DV1s!#DV67K!#7R6s!#7R=sO3S=t!#7R+t!#7R5t!#7R$vQ;}!#7R,R!#7R%Q!#Y^~!#Y^,5!%5e&!tO&6SO2S=u!$%P+:P!#`^0!#8,4!#Ky0!$%_H4Q!%b&/9pf4Q9m!#lw]!#}mL!#lS$VO2S=vQ:SO3S=w!#Zv?!t@:!%,p,!#PEP!tyF=!#m-&!#m'H!$%0;9{!uK/e!#hVZ!~o0B!%/L6!s%&!#]N&3!%8{$=x!#]Q-8GQ2<Q:3f7O2!s0&9!z6+1Kf!%V[$S=y!#gg?!#ga<!%/v23WQ3fQ4!/\p+!#=/+:Pf3p+03`p+03hp+04<O;!uz$!#=4~!#=4,i2l!#~]&!#gy$l!s+$cQ9;!%@-'=z!#^c+6!#=D,:P!#^c$!sN+{!#=C-|Q9@!sA,}!#=B0{!#=B%{!#=B1~Q9E!s[+>0!#=A0{!#=A%{!#=A0>1Q9H!s[,2!#<o+:P!#=@->3Q9K!sN,4!#=?,{Q6!#=>+>5!s_$!s=$!#=>{!#4:-=V!#]d-!#4:'!#^/+!s64}!#zJH!#]W~!#]W$w!#]Wk!#u5E=vQ:J!#u,%!$b8+!#?D+>!#3[W!#?FDQ=xQ!#]g5!%cO$d!1N<'Q=\!#3/K!#Hx,_Q=Af;!%&^+!#]^&3f!#Hv/!#@'~!#@'=QO2S>6!#@'0>6!#@'7R!#@'6u!#@'=uO3S>7!#@''>7!#@'5v!#@'$xQ;|Q:nQ=uQ2=Q:Z!#Wof7s!#WoN!%1t+!#U8N!&i6&!#\j%A!#Wn<!$_90V!#WrpR!u`I!%5'%!#WrXSQ!#_I'Q!#_I?_!u`?!zD9OO2S>8!v^&!zD'8!t7,!zD-U!zD7w!zD>wO3S>9!zD,9!zD6x!zD%{!$dB%2<Q<]Q2=Q5c!tM&!u'&!$U=$2S>:Q1!'K\$4?gS>;!tH+1nQ1zO1S><!'$W%CO3S>=!{2'!xMY!&FoD!#EkF!&X2'>>!$,BO!ug%?!$,E1O!&NuG!&G3$!|0-1yO2S>@O2S>A!yf,\!xU+!yh/!&GB+jO!%[N/Q:nQ>:Q>!%Ds&!vp3!#<7%!vu+!udAXQ7mQ>?!#G-&!uJ:Q>:!%R`0g04@g!xf,zQ1b!#4^l>>!}RIS>B!#47+>A!}F5S>CQ!#l<~!#l<;!&+s%YQ9rO3S>D!#4#US>E!#4&&!#lM%Q>@!$[@$!#4'8S>FQ!#lA0!y7&5zg04B6S>G!%M9+b!#3o%!%Mv&vO2S>H!%K;+>GQ2kQ!xV$BP!%Mp7bQ1v!&@m&!sd$I!%Mpe7mQ9r!zJDH!zJ'S>J!%Mh+=!#4T&zg03hHS>KQ1<f0O2S>L!#H^$>LQ1KQ1zQ8iO2S>!%_;$+04df1g04C!#5='zQ!sb%1O2S>NO2S>O!se$NQ>MO2S>P!#5h$!s<+!s{%!&?+$O2S>Qg04CYQ>OQ>P!sL32Uf!$YA$6Q1vO1S>RO2S>SO2g04DBS>TQ>OO1!wO$!#C2$@!sY/!s4$!wf$TQ2@f1f0O2O1i2m1y!sH$m!sN&>NQ>N!wd&>NO2Q>MQ>Sg04D`Q!#PX/!s%$1K!t20!s18!sJ$!wl$0Q2Ug04EF!s7%g04EiQ1K!t[&4O2i2n1!tW%ni2o1n!s1$o!vA$z!yH'zO2Q8iQ>Rg04FM!z3&!s%&k!s%$!t_9i!sg&2kf0O1!#w~%6!zL&>IO<OBO<O6f0O4Q>Q!#Zv0!#Zj$!#Z|-!$5Vq!u:,!{n3!%QiD!%1CWYQ7!&QMLyQ6?Q>D!#Jx4!t`:!%Pg,!tkW!%/J%!tkO!%}\,!%PQc!~%%8[!&RW$@f1Q1KQ8[!#4Z%UO2O2Q:!1rH$=f!%P8%@f3Q8HO!%P0S!#35%EO2p,1SfCp+03b!%P1/!#nE~!#nE,i2p3Hx!#5s$pO2i2q2Hx!v;$q!|7%O8!$}p2Q!#}Y$!#@$$VO!#}l-!#?~+Q2<Q!#C{&Q!#Cv0>VO1g04G2Q1LQ5\!$;O$1!#D&%!#F9%!#Eq/;yO4!#FA4z!#FA=zO3S>W!#FA+W!#FA5{e!%$J/!s$%g03Tg!sz/!$|z$!s}$O2S>XQ;jQ2~Q>XQ;m!s/'o!s/'q!s/'s!s/'u!s/'w!s/'zQ30Q>X!%Ob4S>YO4S>ZeQ>ZQ6[Q6L!tH$1Q2UO2S>[Q2iO2S>\Q>\Q6LQ!s7$p-0f0!sM+p-0f1g03V0S>]!'P|%6OQ1=Q2i!%gK+!${p$^!${pV[O!${p;f1O2!#9Q$f!#7x%r1si2s1kn200112m00012112r12s!s:&2!s:'m12o!z,$2S>^Q6O!uT%Q6O!uO%!$|a$O4!%iH+S>_!vo$\!sS79!sS4`!sS=2Q22O4Q1^O4S>a!sN=AQ5<O4Q1bO4S>b!sv?1y!sN+c!sv?1X!sN+d!sN=H!uC4e!uC@>!s{+f!sN=Q!s{4g!sS=OQ5A!s{+h!z}$\O1S>iO3S>jO3S>kO3S>lO3S>mO3S>nO3S>oO3S>pO3S>qO3S>rg03W5S>s!zV&:>Q1KQ1LQ1cQ1LQ3V!'uV,>t!#bp%u!#{F$!s@-vQ2:!#E2'2k!u8+1S>wg03Y[S>x!#@S&wO2S>!'@,h@Q7mQ6@!#E=B!#GE-!u&'!'@+1>zQ=hQ=jQ=kQ=lQ=mQ=nQ=oQ=pQ=qQ!#{X1<kQ<oQ<pQ<qQ<rQ<tQ<uQ<vQ<wQ!$dx2;Q!vT+{!#hk+>t!#hk+>u!#hk$!sN+|!#hk,>}Q9@!sA,~!#hk/>|!#G3%|!#hk0?0Q9E!s[+?1!#hk/!s[%=Q>|!#hk0?2Q9H!s[,3!#hC+>u!#hk-?4Q9K!sN,5!sN-|Q>t!sN,6!s_$!s=$!#hkZfEQ<yO1S?7!uk+f@!#=u$@!ui&S?8fM!sL&9!sL,H!sL%H!sL+:!$h:?!s%/~Q63Q!$hA+!&]y06FO2S?;O3!$h`6!sQ+WO3S?<!$hL<!sq%jO2S?=!sf,!$h9$!$h;'S?>!t[3?;!sT'V!tm4cO3S??!tJ$!tE;!sR'?=!u6+!sx,!&ck&=TQ=!#;J,!$ip3!$ir?!#lh&9!#z[3!$i1$8O2O4O4!%r~'!s\4!sL$6O2S?@O4f9!#n'+!$j:A9Q=4!sW$!sx99!tF&3!tF@7O2S?A!tF3O4S?B!$63Z!&^>PDO2S?C!$jV;4zO2O3Q=7!$jH,S?D!#o1Y!&T\9;O6!tzG3aO2S?EQ6?Q!%#f'S?FO7S?G!#r&~2!&x:&!v@%?CQ7zO3Q6@O3!$jA6!$$I$!%%c%2S?HO3Q?EO3S?I!va-J!vaZ!#c4E!x$&~O2S?K!#MWG?K!vs0O7S?L!vp~!vp$!vj'8L!ve88yO3S?MQ?KO3S?N!#^;+!vU~Q2UQ2!}H$O!yu+P!zs;<O6!$r$[!vCK!}O/=;Q?OO3S?Q!v&L!t&@=7!$q+9!v_V<d!$11+8y!%/x$?R!#TjH!xv%R!|]%!sl+<d!su'!}0$?H!&kQ$6@O3!':\,S?S!#zu$S?T!$q7\!s+$di2t4__x6!s4$ti2u4__x7!s4$ui2v4__x8!s4$vi2w4__x9!s4$w!#V<%B!$qg<!s%/!$qs'4!#Bl&vf9O2f5!#B_,?U!$q5$<{O2S?V!$[Z,LQ1Kf6Q3U!#G0-!#C]'f5O2S?Wf:!sr/!&B~'>!$1>$@f9!#@/'Y!$\]/8!$rw16O2S?Zf;O2S?!#}w-!st&:O2f?O2!$>g+:!sa,7O2f<!$t=,!sG%;Q2>!%t@$!#n{$8!$2i$?\Q1Kf!4Mt%?]!#VC'?]!uZ1!sN$Q1Lf:f8!uv/O!&&t6!ur$^!s;5!s+2!$3n<!$tQ$t!s+$u!s+$!4Ai$!4Ad$!$$1+2@fK!#En%_!v8&=O2S?`f7f=fDfKf6p,1Sf>fEfLf<f4fCf3fJf2fQf}OCS?a!#J2,!$$V/i2x3H1!#JQ$xi2y3H1!$u=$yi2z2r!#r4$zi2{2q!s2%{i2|3H1!$%O$|i2}3H1!$u?$}i2~3H1!#\B$~!sk&303H14pB2130i312r1!s2$1i322q!s2%2i333H13!s3$3i343H1!t:$34i353H1!sM%!te%xi362H!}$$3!t8%!$&cr:Q!#WrCY!#WrVVO!%Td<?b!'UZ8O2S?ceQ!s&'6[Q>\Q>^Q>`Q>qQ!#R:->vQ1|!#Q_'>wQ>xQ>yQ!#OdO=IQ=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ!$n51>{Q>}Q>~Q?0Q?1Q?2Q?3Q?4Q?5Q!#M5fQ?7Q?8Q?9Q!#LMR!#Jy'!#JD+!'-c'e!#K&2??Q9[!#J-/!#J+7!#GKD!#F%D!#DjD!#C2D!#Ad~!#Ad1X!#Ad$!#AH6!#;Jd!#;B$!#;:$!#;2$!#;&V?UQ?VQ?XQ!#9W31yO2Q!#9C,!#7H~!#7H$Q!#6^<!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~!sJ,30!s+$!#5t%!s+$!#5s$!#6F$5!sz,!#5Y~!#5Y:?b!'\s8O2S?deQ!s&'!#4Z+aQ>p!#4Z'p,!'|F&Q1^Q8cg03[7S?e!#_&%8c!$0W'!#_#f!'h[$NO2S?f!#_2M2N!&X\8Q!$&oA!$AQ9N!},G8MQ?f!#Es%!&rHQ8!$hS&8O!u1$!'bOF!xOB2O2S?g!'XZ-O2S?heQ!s&'!xM,bQ>o!#:%+48Q45!'X-$Q8ig03X@S?!#{X&8iO2S?!&iw&>!z,%=S?k!v}_!vzA!'4J$1!#JDM91Q9r!wO&x!wOQ2=Q92!#Dn%0!&'v$?l!0lP$?m!#EI+m!%cc%3!wl12sp!wmSAO2S?n!'Uf-O2S?oeQ!s&'!wm,cQ>n!}<4!$5'$8iQ?eQ?jQ!wOa!'jxB!$3%%!'bY'?p!{FK\Q2=Q>U!{>$S?q!{AZ?g!#xH%!vG+reQ!s&'!vG,dQ>m!{63!'M%$8iQ?i!vFe!zoF!~q&!'SG&1XO2O3S?s!#RKNs!{,e?l!tI$S?t!z{,t!z{e?n!'+K-O2S?ueQ!s&'!wO,eQ>l!#Fb2:>!#Fba!#F8~!#F8+!#F2>!#Eu1!%T_'!%6-&=0!#Eu&<!#Eu2S?v!#Ex+!#h|7!#fx&2Q=5!#h$,=3f5Q!%R>$!$1[Y!'>'B?O!#`k1!#dZ~!#dZ1!#d;%NO2S?w!'E/$?x!#dh1?MQ?O!%SO~!%SO'=7!}\'!$da/!#`Jyw!#`J/!#j`/!#_Se!%h?'!#3xF<d!#_E@8y!#_E7!#Jke!#JS@<f5Q2@f4!#]$%!#^$24!'?7$?y!#[O,!%Pu,!$h+$8!#\r-6!#\r+4O2S?zf7!#\u,!#6?$=yQ=y!$3q+y!#\T0=y!#>d%5f4!#\TF!#KoK!#[y/C!uh$!#[v%<O2f<fCp,1Sf=fDf3fBf2fI!$hz/!#L$9!#KP~!#KPbH!#KP9{eQ!s&'!#9H+fQ>k!%;O0!t+7!+Ws'!$BY%>!#Am2!$~j$!#Ank:!$diG7o!#=f+!#J>Q:!$T7&!'a=$!#J=F!%;,0!#B0=!'0E,O2S?|eQ!s&'!w=,gQ>j!#=_+!'/`$!&Sc'!#c\$}!x3$Q!$0p/e!$0V,?~!sO%@0Q?}!#hf/:R!#>P,g04GR!#>R%9;!t31!$,{+!s=,!$-%&!sz$!'6u-!t;%!+aV,Q9@!su3!$-/,@!&&m%@1!$-//Q9E!s[3!$-/,!s[%=Q@1!$-//Q9H!s[3!$,_&?}!$-/,Q9K!sN;@!':v-!#XT&}!s@'UQ=zQ=|Q=}Q=~Q>0Q>1Q>2Q>3Q>4Q!$pI2;Q!wA&!v],?~!vW,@0!vW%!wf+2!vQ1!sc+!vK/2!vK&2!vK4!sU+!vE/!$ag%@2!vE4!sU+!uo+0!v?2!sH52Q?~!sH+@0!s:&!#c0~!#c0,!#c&$v!#D33!#by3!$0M'<~!#c&G!$+o<7!s64?A!$-%=7!$,F$7!$,wC9l!sK/!s20!$,c87Q?@!t$3!#Ee\|Q?F!#E;~!#E;94|O2S@3!$tt$!#E8&!$&Q,!#fB~!#fBM@3Q:S!#fB<!w2Q?PQ!']</!u/y@!t|%!$#^5!#|m&!#hBo!#h6F<f7Q2@f6!#4U%!#Dg25!$y1$!#y50zf8!#D:0!'[V&!sj4Kf7Q5A!s]&Wf9!s]28f<!#EJ-9!sM$Z!#|e-!#{&+!$x+$S@4!s|%!s3%5!#ET'@5!ts1!sN$Q1Lf8f6!#ETO!#jQZ!#El+?_Q?`!#zQ$!${v+!#zT$!#zR,O?!#?u-!#D?,!#jm~!#jm~!#jmAQ!#FC8@6eQ!s&'!#B++hQ>i!#B++!#>@'3d!'%U$Q8ig04Hn!#EneU!#3qF:T!#En'!'IFR:W!z_&:V!#Eo$!'I:=!vcEOO2!''l-O2S@7eQ!s&':i!v^%!''N8g03\RS@8!t/&?!$S5&>_Q>rO3S@9O3S@:eQ@:Q60Q64!$P`$@;Q@9O2Q1iQ@;g03]XS@<Q1Jg03^_S@=Q6~Q6CQ2~Q2|Q32!s/&!s8+!s//30Q2|!$YZ+S@>Q2~Q1?Q;1O1Q6WQ;!+os+2S@?!sD/!s41!sR&?O2!s<62O2S@@!s?6H!sU1!sy8O!sJ?@@Q30!s4'!$[s4O3S@Ag03`2S@BQ2_Q;3Q;cQ3!#H_$!$%~NWO!$%~-O2Q>YO5O7Q!wj%CdQ@Cg03a>p,2fxQ1JQ!wN%@>Q@A!tD&>Yp+05[!tFQX!tF0S@DQ6a!$'G$Q2_!,/>%YQ2ag03bI!wr$dO1S@EQ2~Q;1Q6i!$UZ%~!x9'x!s4,A!sK-]!s=+6iQ1^!s40_!s40`!s40a!su,2!s/'4!s84!+{=%!s]+6l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!s40u!s40v!s4+:|!u#'O!sF-y!sF,~!s=-{!sk0|!s40}!s40~!s4/70!,'Q$;!zm8!s$QS@FQ2~g03dZS@Gg04JI!&[;%1bQ7?!'+C$@GO1O3S@HQ1ZQ7N!tZ&\Q!&cc'!&cR'!&cA'!&c0';a!s/&!&c9'1[Q1MQ12Q;6O1O1S@I!',h%!sJ/!#Rx%!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=86F!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=%!&kI-!s$c!t2$hQ;i!s/'l!s/&7F!s/'E!s/'K!s/'R!s/'U!s\'yQ30Q;h!~#%J!t15!$q2$;hO2S@KQ!&g&$!sg%7F!u_%!s=0R!s=9K!s=9E!s=%30Q@K!#4b+Q@J!tH&>\Q;1O2S@LQ6O!s4%Q>hQ72!sr&!s=/!,5{'!sB6fQ7O!s=6e!sY>dQ7H!s=6b!tK9a!#5j$!s=3`!t/>_!sB-30Q@L!#7[79S@MQ:l!#DW&0Q6Lg03e`S@NQ64!'EY$2S@OQ6OQ!s9,Q!s[$O4S@P!#CT%Og03fi!#>|+6C!#?#%!#@K4@D!#?j%S@QQ3!'Fe%8Q@PO3dQ6Dg03gjS@RQ16!#h#$6f!28w%1iQ16f2O1f1f0!'n/'>Kf3f2O2!s/%!+qM$@S!#OX%!sI+2f1!sI%!$tr$!,Er$6f3O1!sA$!$Mo&@TQ@S!sB&4O1!t$$!sB&g03i!3[%&3f0n20!$yf&12!s-%0i372b2pB0137i382b1!s2$!$Po$oS@UQ!uM4@TpB1137!s+$8pB1!sO$Vf0Q1<Q2`Q1nQ2_O1S@W!%-c&_!w8%!uM$!sK%!uO$Q1<Q@WO2O3d!%4m%O!5gW&f2Q8_Q@;Q@9!s+$!#I+&!$H&$\!$H&VYO!$H&<@Xf0O3i391l!uu$9f1Q@<!y17QO7f0O6ON!,M&,<g03iVS@YQ@Xg03j[Q@MO1S@Z!xa$2<Q2{!uu$|Q!5ew$3k_g03lgQ;3g03moO2Q@ZO2O2Q3!xx$[Q!'Js&!xr%S@\!'K#%!-3<5!tM%o2S@!'P5&ZQ@XQ@MO4!,N`:!-6G%5!-6G&!s@%f0!'G}%@Xg0406!u;&^O2O1g0418S@_Q@X!s_$g042?!sG&`O!3_a$O4!#VZ&!,Lv$!v?/Q@Y!x%&]!x%WZ!x%?aQ!w/0!v\+!vS+_!vS8Q!vN+[Q@a!vN@!3w}%5[!vN:aQ!vD%Q@_Q@a!sy&!v59!,SPO!#K8&]!so$S@b!,SSZ^!,SS'\!vp&\O!,SSC`!,SSsa!{3%c!wR1!#]&&!#]2+!,|M4!yZ1_!yZW\!yZ?d!yZ=!t}3!yQ0]Q@d!yQ5@b!y:5d!y:/d!sb&!y:3!u\0`!u\W]!u\?eQ@Zf1!u\5!wg+b!|8B^Q@e!|8@!-<J%5^!|811!u|'e!u|/e!sy&!u|1!|0Pc!t>&a!|0&f!|0[b!|0+`!vh&`!|0Ed!|0te!|0%g!|0T!yL+b!yLW_!yL=Q@Zf3!yI51jf6f1O2Q!tz3!yF0a!tc&c!tcW`!{1?h!}+6f!z-+4!z-'h!z-/h!ta%!z-4!uP47!uP$!wX%f!{yBb!uY&d!uYWa!uY?i!|x@!-@C%5b!|x15!up'i!up/i!sP%!up0!|vPg!t<&e!|v&j!|v[f!|v+d!uz&d!|vEh!|vtif!,fUV!y=29!y=-h!y=Be!y=&g!y=Wd!y=?k!{p6j!x~+8!x~'k!x~/k!ta%!x~2!t}-f!t}&h!t}We!t}?l!{<@!-C6%5f!{<19!u<'l!u</l!sP%!u<-!{:Pk!t:&i!{:&m!{:[j!{:+h!ux&h!{:El!{:tm!{:X!xa+!'Ez&j!xaWg!#97>!z]4m!xG+<Q!'nj-k!tIWh!z+?n!yF/n!x\%!yF0!y19!-Eh%5!-Eh$S@o!u#+=Q1n!#lc%pg04KOS@q!sP%><Q!,o-%!te$!-ES$!t7'S@r!%ZZ+!v%/!t$2!v%+l!v%Wi!v%?sQ@E!v%+s!u&%@H!v%D!47A%5k!}H1>Q@pQ!uq%k!uq3j!uq0!zN%ef0O1Q@rQ@UQ!#V%'eQ@p!#Uy&d!#Uy2e!#Uy+p!#Uy/!#7#&k!sM$dQ!6La%<!sj$dO3Q@pO3Q8_Q1=Q@pQ1=!uQ;o!uQ&m!uQ1@f0!uP&m!uP3l!uP0i3:1bpB013:f1Q2ef0O6!t:;!3$^%5l!t:1?!u{$!t;$l!t;3k!ve1!w0$!#4HQ!{X$m!u0%<g04LQp!+9b\!vQ$!s|,!tt&mO1Q1zf0!$#kG!$#Q@YQ8`!%tO+!$#DD!yE%8[Q8!$q~$!$F$:C!vUSo!wY&n!wY3m!wY'g!uy2O2O<!x3%!3i,D5oO8g04N1!wRT!40k+!4QZ+p+060Q1z!tv0o!#d0$t!w]+>BQ>C!&`/-4DO!&#a08_Q2i!sh$i!$'7%1z!%h+'S@u!%p{%!#aK$v!s}'EQ>F!&^N-!s}42=Q>M!sb$S@weQ3iQ1@Q@tO2S@xg04OJS@y!u-4zO6!t^/g04PZS@{!4dAF!v3%O8S@|!u7-!+YS$og04QcQ6!-Dn&3OQ1L!sa%O!#i7%6M!sE+p,!3Uj'!s>0!3Hw2!sC2F!sC?!31=0!sC2!2~N0!sC1!$1x'!2tC$!s`2!2r4+k!#jW$6M!#jW0S@}O3!%rO$g04S2!uR&Q@}!s;%!}sH8Z!}IE8\!}>=!+fs%!'KS$@~eQ@~e!tGH?p!tGE?q!tG@Q>MQ:DO2SA0eQA0eO7O5Q@{Q!y<%8iO3eQ@xQ!z8$!$Hp73!%o/~!%o/'!&'&%!%mB'!'I~]:c!'I~M!+ZR18yO3SA!&ei+!&;sj2<Q7w!%my$<Q:ff!$?d$f2Q1K!%n9$O!%n/G!s+$C!+PP$5w!~_%3lQ3kfsp+03h!+P90OE!6WfB!#8<$60Q><Q@tO3O8g043BSA2!#JkK6!4Jd%6!4JdW!#8h&6!4Jd'6!'q3%62!#JhC6!4Jds6!4JdSfDQA2!vBD!01_%62!#A:0EQ!6]P'!vSX!01p'6!,a[%61!vSE!01pJ!#UC'EQ2nO2SA3!6[D,!sG3pO2SA4!sG>sO2SA5Q2u!sA5wO2SA6Q2yO3!w[15!w[&!02xK!{5&1!#@K160!#@K$SA7Q:n!wj;3!wj&1!wj1DQ2eQA7!wk]2!sd$!wl$0!t^/SA8O<SA9!sy$!#Aq@QA7O8SA:!x?94!x?'SA;Q2jQ!6ax&!v+&7!v+36!tL%<O3!6b@6!y%;SA=!x#0D!y+&>!6aJ-A?!sJ3!y/$@!sJ0A!sJ3!y2$B!y2$SAC!sD3!y5$D!y5$SAE!y801jfF!#\x+65!y>5SAFO2SAGO2SAHO2SAIO2SAJO2SAKO2SALO2f4Q:nQA9QALg04T@!xKUA8QA8!-eQ$1CQA8O2O?!sz$:QAKf0!s1$=QAJ!x&,!wo'g04U!+Md%67!wT%Q1zQA<f!+XP4!$^R0!${M'9WQ9ZO3!$^<3!#?5+!+gjC!$['F<Q8{!$L5$!+7`+!#=5X8?!,Ys07pO!,WUY2=Q;N!+U7$<Q8Ff3O2Q<g!#<6?!&'9,f7!&\H$o!,V21!#A;,!&^z9!%$19=0!wP/SA!+P5$3QAM!$brC!%#~+!&eC/!s='4!$b3+!,HQ-AN!$aYF!xL@A1Q!,E3/!xAB!+n+Q!$qpA?!,C,J!%&<C!,C,~Q!'PfE!$UB%b!+_H$AO!uNK|!wdBO!uNT!#G:<!$c'/!y'F!&EC,O!&hZjB012H!s+$!,AE?!$w5%f1O2SAPf2O!,?Y&5Q2=Q?y!&Yd'!&\W%?y!,@&28!#Tx&Lf4Q45O!,cL%AQ!sa-9Q2=QAQ!,@#5:5O2f;!$aW&f4f!sb$R!&G\0!#;x6!&igG!s+$!,?G+43Q::Q:;Q!-33%1!'kT&kf6O1f7!+af$gp+03k!#4^$=!#OI21Kf5Q2kf4!#=p$S!tw$e!#XO;K!#XO:!#X+=!sZ3!#Wy+A<O2SATQ!#Wt,!#?I&U!#Wt0!+e3+6Q2kf5O1O2!&CN$2=Q@uf6!#CP'o!#;D3!#6x?9j!#;J/!sM3g!sM-W!#;q5!#7;4}!&h25!#6lk?w!#6lI!#=-E?w!#=-T!,oTb?!,ra%AV!s-$!uI$!'S6'!slF?H!%vz$7mQAV!#5z+!#5/X!t>A:!t30!#Um0!u}W!#5p%!u='8XO3SAW!urNAW!$g5'!wv+!#6`c!#6<4AP!,Os'Lf4Q1S!+RP$!}7&:6!'yO$=Q?yQ:!/?K':7f7!sJ+AR!$pH%yO2SAX!#5b&QAXQ1v!,Q?%!#5bY!+o~2!#5>'f3fy!#58$9!#4N0!t`%S!#32'>Mf!u+$eQATQAUO6O=i3;3Ha!$H\$;i3<3Ha!$H]$<i3=2Hc!s2$=i3>2v0!s2$>i3?2w!s2%?i3@2a!s2%@Q:nQA?QAIg043\SAYQ1=QA>!#tR-63!#tRU60O!#tR<AZg044:SA[Q@FQ2nO2!$kp$!#MM%f@Q2nO1Q60Q1=!#Mc+2SA\O6QA?!#rR%!-fB+=!#M8$f0!#N8,!uU$:SA]QA\QA3f0O6i3A1ApB213A!um$AQAHQ!uh&@!uh&AZQ!td&p!td6pO1Q!tS%A!tS3!t7&4f0!&L7$!t2&CQAG!t2'B!t24s!t2&2uf@Q2s!uj+2uO2SA^O6QAC!t7&2u!u^/2u!uX'QA^QA5!tD2EQAF!tD'D!tD4w!uP+Q2xO1SA_f@Q2w!tL+A_O2!-jS$!sf%A_!#vf'A_!tT0y!tT+!#x=,A_Q2y!#x=&x!#x=1A_!#x='2y!#x=0A6!u<-2{Q33f>f1g045>f1Q3!s%$6Df0O5O2i3B2Hr!tJ$!#3&$3O4!s$5i3C4HAF!$x;$Ci3D4HAF!$xO$Di3E4HDI!sB%Ei3F4HDI!sB%Fi3G3Hms!s3$G!tl%i3H4__rc!s:$H!tG$Gi3I4Hinv!s4$I!&Zn$n211100001012!s/$0!#~N$Oi3J3Hf!u&%J!sSEK2HR!sR$K!sRC!s+$5!sL'0!sL-126000i3L1e!u-$Li3M5Hacc!uQ%Mi3N4Hac!uK%Ni3O4Hsok!s4$Oi3P3Hfb!s3$Pi3Q3Hv!s3%Qi3R5Hpin!sk%Ri3S4Hsc!vg%Si3T4Hsc!vg%Ti3U2C!s2%Ui3V3C5!xN%V!s9'W4C1!+,1$3Wi3X3AM7!uk$Xi3Y3AM6!s3$Y!uR+0!vL;Z3AM5!sS$Z!sSE[3AM4!sS$[!sSE\3AM!{K%\!w%7!sS1]3AM!#7<$]!sSE^3AM!#7\$^!sSE_3AM!#7Y$_!sS?!zi%`3A0!wV%`i3a3Wao!s3$ai3b4Wlb!x#%bi3c3Ww!s3%ci3d3US8!s3$di3e3L7!u?%ei3f4L14!vO%f!zwEg3L48!sS$g!sSEh4L16!sT%h!sTEi4L17!y&%i!sTEj4L18!u,%j!sTEk4L15!ui%k!sTEl4L16!wV%l!sTEm4L12!sT%m!sTEn4L12!v2%n!sTEo4L13!v2%o!sTEp4L19!u\%p!z3Eq3L4!u,%q!t%Er3L6!w4%r!sSEs4L11!tV%s!sTEt4L2!s4%3t!sTEu2L!sR%u!uXEv4L10!u+%v!t$Ew3L8!w_%w!sSEx3L5!w^%x!sSEy2L!t#%y!sREz3L8!uW%z!sSE{4L22!uW%{!sTE|4L20!tW%|!sTE}4L21!uY%}!sTE~4L23!xa%~!sTD404L2!z:%40!sTE14L2!w3%41!sTE23L9!sS%2!y8?2!sS$32G!u'$43i442G1!s2$4!s^+0!s^82i453_H!s_%5i463SST!s3$6!zRD473SPB!sS$7!sSE83_H!tb%8!sSE93_H!vr%9!sSE:2_H!sR$:!sRE;3SSS!sS$;!sSE<3RTC!sS$<!wEC!$HvN2!$h|%2!/xE_2!/xE'2!/xE%2!/xED2!/xEs2!/xEUe!z+'=2A!{E%=!ze?!wS%>2A5!sR$>!sRC!y{2!sL?!ytD!ynK?2A!{C%?!sRE@2A!{B%@!ylp?!yl&=!ylW!5L#'>!yl+<!yl&<!yl,!5L#:@!yltA!ylVi4A3HHIpB214Ai4B3Hfl!s3$Bi4C3HKF!s3$Ci4D3HIN!wH$Di4E4HOU!#5I$E!zDEF5Hstrm!sU$F!xYEG3H!#5x%G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2H!#5w$K!sREL3Hsp!sS$L!{1Ci4M2H!#6K$Mi4N4HGR!vd%Ni4O2MF!s2$O!tAEP3_H!#3:$P!sSEQ3_H!#3;$Q!sSER3_H4!sS$R!sSC!y>ES3_H3!ss$S!sSC!sL$5!syET2Zs!sR$T!sxH!#<TC!sL$!#5We2!sL'Si4U2MP!s2$U!w6EV2M!z#%V!tRH5!sLH!ul~!ul1!u:%W3Hsc!sS$W!sS'1!{g<X4El!-yY$4Xi4Y3Eh!s3%!#V4D4Z3Ew!sS%!#V4=i4[3HS!z4%[i4\3HRZ!s3$\!t/E]2H!#4V$!#Ue'10!u>;^4Hstr!sT$^i4_3P2!}G%_i4`2P9!s2$`i4a2P8!s2$ai4b3P2!tg%bi4c2P!#EF$ci4d4H2!#T3$4di4e4HSPL!s4$ei4f3HA!~v%fi4g3HDI!s3$gi4h1X!s1$h!u5$ni4i2m!#<m$ii4j4reg!vK%jo").
Qed.

End Walk.
End FXG.
