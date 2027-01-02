(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 0bda2cf04711c4f765a4fcddea98cbf8 *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, after
   the match arm's insert loop (f + 0xb3c: match_available := 0, match_length := 2, strstart := a5, then
   bflush ? FLUSH (f + 0xb7c) : the loop head), the match arm's FLUSH_BLOCK_ONLY(s, 0) set-up (f + 0xb7c -> the
   _tr_flush_block call, ret f + 0xe28) and its return to the inline flush_pending's _tr_flush_bits call (ret
   f + 0xe78). Kit: DSlA6a_1's (               ). *)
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
Ltac2 kr_t_DSlA6a_16 () := KReplay.lz_vm "#%B6C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp7ILREGSL!z]25Logic2eq00C8!zUUPropExec4getrK!|'D!}@>1Z!}9/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC!}or;ds_strstart!tG<2le!vT@1!s`>!s|=3pow!xy83and00!viY7BitsLib2BR!zzg6Segs6a8s6a_segs!#4hqFd!v<=mul!x[s>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!w$x_!x{$!t$r<ds_hash!t'$!#8@9x00I!~DU4LibA5ExecF7mstepsF!#90amkst!#34m7s6a_romC>!|ng!#<'%63FXG4Walk9mpost_pcL!#5yU3D6S@DeflSlow6_6_free7exit_st!#Df;3nat!#78Z6MemRel4cell!#5D<sub!sC<6of_nat!#?ro6HREGSL!t_=div!v,<4bool!v-[9!#>'$Tac6reg_inK!t5<list!#?y3!sF31K!tuA2!#<7`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#4be9TreeM!s0$tree_len!toc9dsl_pendA!|?`9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#D+7notK!#QwB2!v2`5cell!xUc8p!#@&%K!#64?2!sEA1!{&f6ZIface7arr_len!sxrge!~[c6p!#BJ$!sldhea!{/[Z!#47&z!#47k6p!#Bq$!t_a9zsl_inpu!#:~g<DeflBlkApi6a:zsl_outA!#Uph!#Ia+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_outC!#6@;length!#Ier:cs_out_!#Mju<cs_avail!#?n]!v<'5zp_in!tps8cs!}ym!y,,5dsh_K!szq9dsh_flush!#b_q6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|{&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#BB^!{J'8z!#C2&!#MGfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#Hw75proj1!x/k9!t>&ok!x5j6uar_on!}GWLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#o>A7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!{Mk7A_SHGOT!svpVAR!#6FkSHB!vbg7TrApi6a6ubt_S8!#AOqUBT_!#pI<6modulo!#<yY!#dL,1_free6wf_wsz!suolbs!suk5wf_a!#KVq8apart_ijI!#{T<0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#952Peano2lt!siB5mkre!#gZ34Znat5Nat2Z6inj_lt!#}J72eq01I!t/5:ZM!t:,!sw$!vM$!$/[=!#e=$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#jXA1!sxA=!sx0C!xo<4fin!#]MY:FillWinMem5!}J$!|X,5Lists7ListDef3nth!xe=pro!$&/X!#3x'!#YF%_free:zr_!#MZ%K!tAA!$+F<8eqb_spec!u'<7reflect00!#qZ<eqbK!v/:6Forall02I!w?X6!#q[$8sideco!$,e\!sn+c_deno!#WeY!#s9+3mkE!#Zy;3app!t/c6NoVa!#j:Z!sm,2F!#utc3F0'K!x'i5!snY!$6U,4expr0:!snj3!snj2!snj1!w-j1K!$G;?5Instr;branch_!sX$2!tHj3!sn`6!#4}$01!#A}g!#Gp$Sym6sh0_rd!#>w?2!#>YE8!sJF5!#<UH3!#=GD!t`G3!uJ@3!shF6!tWE!tzF7!sIE4!$3B8or!$2R`3rdnC!}4c2ed!#{0C1!$Pw:?!s<26BvBase=bytes_le_to_Z!#7'b=symex_read_le!#[M78eq_ind_r!z@I!#>R<9mod_small!#Tsg!$1`&9sh_apartS!#>jB1!#=z_9scs!#={h=!t^%_of_rev!#LL73and!t~[!t7,7pins_okI!#9=h0!{wevv!uJc8vb_go!#@Qe8f!soj7rg!so$I!#:Af0!#Rm=9is_nonneg!#KS59SatDivModCZ_div!sP&!sW'!}K;>pow_pos!sNC:pow!tKJmod!tKJ7div_mo!#[0<=mod!tl$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#L,;:comparis!wz7!uW,!sL%eK!#Pw?!#WN/2!#6eC5Psatz!#<P7!sO8!sxL4!#<\=3Pol!$XjA3!t6K5!sOK7!vVN1!#?{E!#?5E5!#?575False!#P3a7flat_ok!#OF<s!#VFZ!#3K&sok!t/@fst!vqN3!#@%J>Riscv!sE+8store_ok!#6Xb>!#@+$!su'!wa3!#bE%e!#63?!#az$e!#oj@;bv_unsigned!#c;A7!#c~%!sMB9and_morph!#B38!#dh$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#efDapp!#k=<to_na!#A4c8!#;u%!#<fV!$U1,6acc_in!ska<rng_acc_litZ!$T=y4FRsd!t&z3FRf!t%}!#APY7!xY%F7accs!~d\!sl'8run_accs!#JSo5dslCA!{1c;entry!$u&$!u\a<symexF!#i,%!#8R^9sym!$vd%1!#Eh`s!uT$!$#iW!sl5!tZa!uK-!#<r`3run!$yr=N00!#8w@5bv_eq!#>E`reg!{}]!vu+_reg!#L%dchang!$UTZ!sn-sr_pi!$XhZ!uJ&5sr_i!#A7ainv!vyc4s_pc!sh`9mem!#V$^!v-+_log!#][U7CatExec6wbytes!#\ORZ_to_le_!sc%!$#_oEDI_st_match!$I&$abl!$mqsCse!t25!u>pB!u>/!$MGx@!u;,!t/&!u8p>!u8%!$}q'!$NRrse!t'-!$@Zp9AF_!{@&!|&]D!vs%_!{S1!}eY!$ak$;sub_frang!sobA!so-_later!su`@!su/here!$/u9x!#p,i!yy+7DI_eqst!$bNl3arr!stf4Prog3blk!%:Dr5cstrm00K!s~r!%;D11!x~acell_write_other!#ld;tra!#=ia6s!$gF]!#?E+:!$u_$_sub".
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

(* ILREGSL: the kit's (DSlA6a_1) *)

Definition MPPINS : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3); (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3); (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3);
   (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880));
   (12, EAdd (EShr (EAdd (EVar 32%nat) (ELit 160)) 3) (ELit 2147450880));
   (15, EVar 35%nat); (13, EVar 36%nat); (14, EVar 37%nat)].

Definition mpost_pcL (sn se : Z) : word :=
  if sn =? se then ((waddr! (AddrA.f_deflate_slow + 0xb78)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0x168)) : word).

(** * f + 0xb3c: match_available := 0, match_length := 2, strstart := a5 (= strstart + 1), then bflush ? f + 0xb7c :
    the loop head *)
Lemma mpost_blkL : forall regs m1 m X sn se,
  DI m1 m X -> AF m -> SPLL m -> ILREGSL regs ->
  getr regs 15 = zw (ds_strstart X + 1) -> getr regs 13 = zw sn -> getr regs 14 = zw se ->
  0 <= ds_strstart X -> ds_strstart X + 1 < 2 ^ 31 -> 0 <= sn < 2 ^ 31 -> 0 <= se < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0xb38)) : word) m s6a_rom)
           (mkst R (mpost_pcL sn se) M s6a_rom)
    /\ DI m1 M (DeflSlow6_6_free.exit_st X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ getr R 15 = zw (ds_strstart X + 1) /\ getr R 24 = zw ((S + 172) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [5; 10; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_16 ()) [] "#<eGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1DQ1Dg005lS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Fg008XS1Gf4f3f2O<g00:0S1H!s]:Q1FQ1Gf4O8g00;DS1I!sO%5flush!sI$f5O4g00<VS1J!sC%2spf8O3g00=kS1K!u[%>ES1Lf9g00?FS1MQ!ve$?iS1NQ11!s%'!vY&OO1S1PO1S1Qg00@GS1Rg00@cS1SQ15Q1QO2dO3O2g00AFS1Tg00BJS1Ug00BgS1Vf6O1Q1N!sv%2O1O3Q!tU$Q1Lf:Q!tK$Q!tF&2!tF/WO1S1XO1S1YQ1RQ!t<&Y!t<&Q1Tf6!ss1;!ss-2Q!u-%ZO1S1[!sf-[!sf3g00DCS1\g00D_S1]Q1Vf9O1!uF$E=S1^Q1UQ1Vf:!u</g00EYS1_!t:'!u%&`!u?'!vM$aO1S1bO2S1c!sX$F6S1dQ1\Q1]f:O2S1eQ1^f:Q1cO2O2S1fQ1ff:Q!yXH!xy&?f>f=O<Q1dg00FQS1gg00GRS1h!th'!s%/1!s+1!s//!s5+!w<$iO1S1jO1!s$,S1k!s,%l!s</!s9%m!t::1Q!sT7n!th=!s/%k!sZ3!s^%og00HfS1p!v0=O6S1q!vU1g00J7S1rg00JTS1s!sV$!x8&!~r$tO2S1uf?f>O;!ve%L3S1v!wIM@f?g00MDS1wf>O1g00N^S1x!s2&P6S1y!s2&QNS1zf>O1O?Q1d!zv$Dg00RfS1{f>O1Q1{!tm&O3!sG/T@S1|!sG%|!sG-KQ1DQ1s!s?%!uO'O3O2O2!z,$U]S1}Q1>!s%$}Q1B!s%$dg00V7S1~Q1hp,3RNGg00W?S20p,2fxfD!|S$<!wk-1!yC1!s;/!s8/!s%%4O1S21O1S22O1S23O1S24!x5-25!xJ626Q1RO3S27fBg00X@S28O5Q!ta'1g00YSS29f@f?O2f0Q28O5O4!vB$!|;NCf0g00[4S2:fAO1!|E$Q!#6kB0O8S2;!sP$Dg00\DS2<!s1&cS2=Q1hfEf2f1f0O5Q1\g00]eS2>!si&N!{M41!vB&?O1S2@O1S2A!uz%BO1S2CO1S2DO2S2Ef3O2S2FQ1\Q1Uf4g00^BS2Gf3O1O2!t,$O2S2HQ!tR%6f5f4f3O5!#:C$!#:I%2I!s/%i201vpB1120i211w!s1$1i221a!s1$2!y-%^bS2!#9+,1O3S2K!zH'=Q1Lf1!#6a&Q!wx&LO2S2MQ1T!#5|%A!#5|-S2N!{2/!sh1!v9%iO1S2OO1S2P!sx&QO2!su%g00`6S2RQ1Up,1S!zP3!y|%S!y[,TO2S2UQ1_Q!#7-+!#7>$2VO2S2WO2S2X!#4+6!s%A1!s%CaO1S2Y!{>5O1S2Z!s=7!sE,[!s,%\O2S2]O1S2^O3S2_Q16Q15O1S2`Q1Kg00`SS2ag00a3S2b!{,$b:S2cQ2`!vm-!yn$d!ve&eQ!sE221O1!sB$!s?319O1S2f!s^&g!sE41Q18O1S2h!sf&S2ig00bZS2jQ2`O1O3!s$%S2kO2g00c:S2lO3S2m!xd,3f!x}$nQ1LfFf1O2O3!zX'31r!zB$!#4g%!s$'i241MpB0124O2i251R!s3$5!~^$1gQ1hQ1mQ1nQ1oQ!#8C2Q1ufAf@O!}m%!#7rMCfBQ1w!{'%x!s,%y!s,%zfA!#7^/Q1{!s?%!#7Y5Q1|!sB%!#7T6A!#7T6!tvSDfCQ1wfB!tv%!s,$y!s,%zfB!tv4B!tv>B!tv;B!tv5Q!#9E6Q!#9@,!#7X'HQ27fFQ!#7l0Q29fDfC!#7g]Gf0Q2:fE!#7b&!#7>&Q2<!s+$=Q1hfI!#74'!#5T&!#5O$!#5J$!#5E'Q!#50-!#4p-EO!#F+3dQ2_Q2`Q!{8+!{/%J!{;%o!{2'!{,7!{$'!z{/!xWNFfEQ1wfD!xW%!s,$y!s,%zfD!xW4E!xW>E!xW;E!xW7!s{-F!s{>F!s{;F!s{3!yRMLQ27fJ!yR6HfG!yR^K!yR%I!yR@M!yRbI!yRLN!#5[-!yOK!wY'H!wY>I!wY;I!wY5!s]-J!s];J!s]1!x6MPQ27fN!x66LfK!x6^O!x6%M!x6@Q!x6bM!x6LR!x6]|fL!w;;M!w;1g00cZ!#;8COfN!#Or+d_S2p!sY/fO!sR'fNO8!sK%ejS2qQ1h!sB%fN!wT$g00g4S2rfNO1!s5%hKS2s!sM'p!sM,iTS2t!tY+fO!vE$g00j[S2u!sz%g00k_S2v!v`&ufOg00lgS2wp,1pO1Q1uO3!#W9$n4S2x!uy$A!sw&0O1g00nMS2yQ1@O1S2zO3O1S2{Q!sP'fQf1O1Q!s?%!#?8&61x!wP$6!wP1!tP$!v21P!v2+O!v2$Q!v,%!s=$fO!z[%2rfO!v$$Q!u{%P!sV&!sC%!uv-P!u[+!sf$Q!ul-PQ!ug3Q!u;/R!u;4!u65!}/MUQ27fS!}/6QfP!}/^T!}/%R!}/@V!}/bR!}/LW!}/V!xl2R!xl+Q!xl/S!xl$R!xl+R!xl/!sV%R!xl5S!x[+S!xl3S!xlAU!xlH!tl'T!tl$S!tl+S!tl/T!tl$S!tl5T!t[+T!tl3T!tlAV!tlD!zXMYQ27fW!zX6UfT!zX^X!zX%V!zX@Z!zXbV!zXL[!zXW!xJ$V!xJ$U!xJ+V!xJ/W!xJ$V!xJ5W!x9+W!xJ3W!xJAY!xJF!tW$W!tW/X!tW$W!tW5X!tF+X!tW3X!tWAZ!tWB!yyM]Q27f[!yy6YfX!yy^\!yy%Z!yy@^!yybZ!yyL_!yyWrfY!x5/[!x5$Z!x55[!w|+[!x53[!x5A]!x5D!tK'\!tK$[!tK5\!t:+\!tK3\!tKA^!tK@!yXMaQ27f_!yX6]f\!yX^`!yX%^!yX@b!yXb^!yXLc!yXW!x%$^!x%$]!x%5_!wp+_!x%3_!x%Aa!x%B!t61`!s}+`!t63`!t6Ab!t6>!y7MeQ27fc!y76af`!y7^d!y7%b!y7@f!y7bb!y7Lg!y7W!wl-b!w[+c!wl3c!wlAe!wl@!sh$d!sy3d!syAf!sy<!xeMiQ27fg!xe6efd!xe^h!xe%f!xe@j!xebf!xeLk!xeWuff!wW3g!wWAi!wW>!sf$h!sfAj!sf:!x=MmQ27fk!x=6ifh!x=^l!x=%j!x=@n!x=bj!x=Lo!x=Yj!wDAm!wD:fV!#ccOmflQ1wfkO1Q1x!s,%y!s,%zfk!#cc%g00noS2|Q1hfmg0102S2}!ti'!uy%g011:S2~g011YS30!s8$28S31Q1DQ1wfl!$'8$13JS32!s:/O7!vW$!t'+4\S33!t''`Q2~Q2~Q30O1O1S34Q!sw&x!sc%Q!sr&x!sr95bS35!sr,!se,y!se1y!se-g016hS36!sj'83S37!sj%!v`&1SQ1z!sX$6!sV%99S38!sV$!sH$!sD'4!sD%:BS39!sA23!sA%;^S3:!wrMnfm!sg'<g01=3S3;!sK$!vk&!u~&!uF&!sQ'5!z%/!}RMrQ27fp!}R6nfm!}R^q!}R%o!}R@s!}Rbo!}RLt!}RW!yv$oQ!{j3!zg'!y{'wfn!y{/!s5&!zb/pQ!{Q/!{D/o!{D1o!s`6!{?:!s`0y!s`/!{:%pQ!{58o!{5&Q!{0%p!zm+o!{0&Q39!s<2!vt$!z~Oqf!sb+<Q!zy-!wu$!u[$!u$&!sL'!zy2!us'q!vU<p!vU1p!vU3q!vU<!s`0y!s`/!vU%q!vU9p!vU1q!v?+p!vU-!s<1!vUTrfq!sb'!vU0!u<$!u[$!u$&!sL'5!~NWvQ27ft!~N6rfq!~N^u!~N%s!~N@w!~Nbs!~NLx!~N\s!z3<r!z31r!z33t!z3<s!z31s!z33t!z39s!z31t!yu+s!z3-!s<1!z3Tuft!sb'!z30!w1$x!s,%!u$$!sL'5!}`7u!uq<t!uq1t!uq3u!uq9t!uq1u!u[+t!uq-!s<1!uqTvfu!sb'!uq0t!uq%!s,$!u$$!sL'5!||UzQ27fx!||6vfu!||^y!||%w!||@{!||bw!||L|!||\w!yO<v!yO1v!yO3x!yO9w!yO1x!y9+w!yO-!s<1!yOTyfx!sb'!yO0!vO$x!s,%y!s,%!sL%!yO-!u5'y!u59x!u51y!tw+x!u5-!s<1!u5Tzfy!sb'!u50x!u5%!s,$y!s,%!sL%5!{\S~Q27f|!{\6zfy!{\^}!{\%{!{\?p+01@!{_b{!{_Kp+01A!{bV!xq%{!xq9z!xq1|!x[+{!xq-!s<1!xqT}f|!sb'!xq0!up$x!s,%y!s,%!sL%5!z~-!te$}!tO+|!te-!s<1!teT~f}!sb'!te0|!te%!s,$y!s,%!sL%5!zVPp+01CQ27!w}$!z\6~f}!z\]p+01B!z_$!zA$!zbCD!zba!t2&!zeME!zeW8!|_'!xE+~!x[,!vd$!s?'!uj'!xaS!vT$!wV%!sk,!xj/!u_+x!s0+y!s0+!sX+5!z[+!te$B!te/A!teZC!sp$!sk-!te3A!te+A!te+A!te+A!te%!z[PG!z[&E!z[5!t`,!zaaF!za+D!zaCH!zaeD!zaOI!zaW!v7$D!x^/C!x^ZF!w@%!sk%D!x^6D!x^+D!x^+D!x^+D!x^'!tGT!tL%!sm&E!tG6E!tG+E!tG+E!tG+EO1O5!y}PK!y}&I!y}9!t^%!y}aJ!y}+H!y}CL!y}eH!y}OM!y}W!x@QI!tc$!wf&G!uw&g01>ES3<!sG$O1Q1d!sz&!s6+Q2tg01?\S3=!t1@!t#&HO1O8!w3$!si%!ul%u!xH&!$]l&FO2S3>Q1FO!#h%2p+01K!#x\@!zF1I!zF+I!zF+I!zF+I!zFTO!zF&M!zF9K!uR$!zFaN!zF+L!zFCP!zFeL!zFOQ!zFS!sP%f0Q!yZ%K!yZ2L!yZ'Q!yUIK!yU'!sd&!yU-LQ!yH=N!#~~B!t`,M!t`RL!t`'N!sd%!t`-M!t`>O!#zb>!{$1M!{$+M!{$+M!{$+M!{$TS!{$&Q!{$9O!uC$!{$aR!{$+P!{$CT!{$eP!{$OU!{$[!y9,O!y9RO!y9'Q!t|%!y9-P!y9>R!$$uB!tNKP!tN'R!tS$!tN/Q!tN>S!#|q<!z_1Q!z_+Q!z_+Q!z_+Q!z_TW!z_&U!z_9S!uA$!z_aV!z_+T!z_CX!z_eT!z_OY!#6a[!y#LR!y#'T!vn$!y#/T!y#>V!$&rA!wz%!sf=W!$&r:!ye1U!ye+U!ye+U!ye+U!yeT[!ye&Y!ye9W!uQ$!yeaZ!ye+X!yeC\!yeeX!yeO]!ye]!x?$W!x?>Z!x?IX!x?+X!x?+X!x?+XO1O5g01@n!w9C!%3L'ra!wF/,2HH!w:%1!%-{$F!sD$O2Q1\!sN&!$wX&2YO1S3?O2S3@O2S3AO2S3B!sa-]p,1SO2S3C!${]$p,!$xf/!$wV'!s+$!$|G$!$vn/3DO2S3EQ!t,%FO2S3G!t,'^Q1]!#}-'!tl$Q1U!#}?,r!ts$!$eL'2S3HO2!sp$O2S3I!tt/!#rM'!sm+!#r^'!s[0J!s[15!s[35!tJ1|!tJ-K!sm-L!sm0!$1p&!u9,!$2%,!s[,M!tJ17!tJ3!s7&!v|1ZO1S3NO1S3OO1S3PO1S3Q!s{-R!s{/g01BIS3S!y:$!t%/!s8'!tk$Gg01COS3TQ1Dg01CoQ1z!u^'!u`$UO1S3Vg01EJ!sA/S3WO2S3XO2S3Y!tO+Z!tL/FgS3[!tL-^!tL$!s8'!#m,$g01Gl!tA3\O2S3]!s{+^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!#TT%BQ3e!#5TO`!#5T%^!#5T8\p+01[!#5T`_!#5T']!#5TBa!#5Td]!#5TNb!#S>V!w&%dQ3GQ3d!w3Pd!w3&b!w39`!vL$!w3ac!w3+a!w3Ce!w3ea!w3Of!w3W!w&%dQ3IQ3c!w3Ph!w3&f!w39d!vL$!w3ag!w3+e!w3Ci!w3ee!w3Oj!w3W!w&%dQ3JQ3b!w3Pl!w3&j!w39!uy$g!w3ak!w3+i!w3Cm!w3ei!w3On!w3W!w&%dQ3LQ3a!w3O20!w3&n!w39l!vL$!w3ao!w3+m!w3B21!w3em!w3N22!w3W!w&%dQ3MQ3`!w3P4!w3%22!w3820!vL$!w3`23!w3'21!w3C5!w3d!%<5$!w3K6!w3W!w&%dQ3RQ3_!w3P8!w3&6!w394!vL$!w3a7!w3+5!w3C9!w3e5!w3O:!w3W!w&%dQ3ZQ3^!w3P<!w3&:!w398!vL$!w3a;!w3+9!w3C=!w3e9!w3O>!w3WZQ3^g01I!u|D!#QBD\Q1]Q1G!#K\%GQ1FO2O2g01JY!t'i!sN'O2S3fQ1\!s6'Q2dO2S3g!t;$L1!t;]A!t;'g01MGS3hQ3>!#S\611Q2@O1S3iO1S3jO2S3kO2S3l!tP$NZ!tPUN!%LRB7O1S3mO1S3nO1S3o!#T74p!u;,S3q!#ty$P6S3r!#sl'3pO2S3s!s-&t!|r$rp,1Sg01QGS3uO2S3v!s=%!#TU+3HO2S3w!s=&!#S}/S3x!s='!#S_&3KO2S3y!sk'!#S/-S3z!sT'!#Ri%g01RKS3{O2S3|!s?$!#R#'!#Q=$}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45!sz$tQ44!#31OD!#31%B!#318@p+02!%X$X!wO%+02C!#31'!%X%E!s\$f0O8S46Q!#3U7E!#3UdA!#3UNF!#3UV!wN%dQ3vQ43!wWPH!wW&F!wW9D!vp$!wWaG!wW+!%Kv'!w3;I!w3eE!w3OJ!w3W!w&%dQ3wQ4!$41O2L!w3&J!w39H!vL$!w3aK!w3+I!w3CM!w3eI!w3O!%I`V!w&&dQ3xQ41!w3PP!w3&N!w39!ta$K!w3aO!w3+M!w3CQ!w3eM!w3O!%H]V!w&&dQ3yQ40!w3PT!w3&R!w39P!vL$!w3aS!w3+Q!w3CU!w3eQ!w3OV!w3W!w&%dQ3zQ3~!w3PX!w3&V!w39T!vL$!w3aW!w3+U!w3CY!w3eU!w3OZ!w3W!w&%dQ3|Q3}!w3P\!w3&Z!w39X!vL$!w3a[!w3+Y!w3C]!w3eY!w3O^!w3W|Q3}p!z^$!#BWA!us$!%T2%1SSS4!w0$\O!%Su$1TjS4!$M<%2!%;K$3u!w#%!s=,!#GW/!sB3!#G\-!sB4!#Ga,!sz4!#Gf,!s^4!#sV&3{!x[&D!s%$\!#Gl+f1O2S49!#s+$f2!s5%:Q3YO2S4;!#wG$f2O2S4<g01V7S4!xM'af4f3O4!w5%S4>!w>+000i274len'!wL$7i282P!s2%!v^&WCS4?!u9,!$@1&GO2S4@Q2>!w9%O2S4A!u/$g01XSS4B!w9,!uA-[!uA0CQ1\Q4:Q3]O2S4DQ!tg1!t_%!tY/YoS4E!we5!z$$!s?+!%&v0!s?,!#KS/3!#zm%3\O2S4F!sK&]!#uS-\!z]'!zW1!s$/!~OPa!~O&_!~O9]!vN%!~O``!~O+^!~OCb!~Oe^!~OO!%AEV!}m%!t5$!|9-_!}h9_!}h>_!}h>_!}h>_!}h>_!}h;49Q4;Q4<Q!}4+d!}41G!{K>Q!|y+_Q4@Q!|a&Q!|\%_!|\/4CQ4DQ!ssBE!v853!s?0!|;9_!|;3!|0+`!|0T!vQ-`!x$9`!x$>`!x$>`!x$>`!x$>`!x$Me!x$1H!x$H`!x$5`!x$6H!x$E`!x$;`!x$;`!x$<a!x$P!#50Oe!#50%c!#508a!ux%!#50_d!#50'b!#50Bf!#50db!#50N!%I>V!zJ+b!{y9c!{y>c!{y>c!{y>c!{y>c!{yMh!{y1I!{yHc!{y5c!{y6I!{yEc!{y;c!{y;c!{y<d!{yR!vO-d!wg>d!wg>d!wg>d!wg>d!wgMi!wg1J!wgHd!wg5d!wg6J!wgEd!wg;d!wg;d!wg<e!wgN!#4`Oi!#4`%g!#4`8e!uv%!#4`_h!#4`'f!#4`Bj!#4`df!#4`Nk!#4`^f!{`>g!{`>g!{`>g!{`>g!{`Ml!{`1K!{`Hg!{`5g!{`6K!{`Eg!{`;g!{`;g!{`<h!{`P!vM-h!wI>h!wI>h!wI>h!wIMm!wI1L!wIHh!wI5h!wI6L!wIEh!wI;h!wI;h!wI<i!wIL!#4%Om!#4%%k!#4%8i!ut%!#4%_l!#4%'j!#4%Bn!#4%dj!#4%No!#4%^j!{B>k!{B>k!{B>k!{BL30!{B1M!{BHk!{B5k!{B6M!{BEk!{B;k!{B;k!{B<l!{BN!vK-l!w'>l!w'>l!w'M1!w'1N!w'Hl!w'5l!w'6N!w'El!w';l!w';l!w'<m!w'J!#3EN31!#3E%o!#3E8m!ur%!#3E^30!#3E'n!#3EA32!#3Edn!#3EM33!#3E^n!z|>o!z|>o!z|M4!z|1O!z|Ho!z|5o!z|6O!z|Eo!z|;o!z|;o!z|;30!z|L!vI,30!ve=30!veM5!ve1P!veG30!ve430!ve6P!veD30!ve:!uU2!s?0!ve;1!veH!~aP5!~a%33!~a831!up%!~a`4!~a'32!~aC6!~ad32!~aO7!~a^32!z^>3!z^M8!z^1Q!z^H3!z^53!z^6Q!z^E3!z^;3!z^;3!z^<4!z^J!vG-4!vGM9!vG1R!vGH4!vG54!vG6R!vGE4!vG;4!vG;4!vG<5!vGF!}}P9!}}&7!}}95!un%!}}`8!}}+6!}}C:!}}e6!}}O;!}}_6!z@M<!z@1S!z@H7!z@57!z@6S!z@E7!z@;7!z@;7!z@<8!z@Fg01[C!#4T&g01\]g01]!vV'8!~$$g01^J!s83_X!s\-`]Q2cg01b3S4Tg01c7g01d;Q1<g01daO2O1Q2jQ4TO1O3!vD$g01en!sw%1g01g!z=%!xw$2O2fIO3!x}&=!t5-h_S4U!%~C%!s%/34O1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[g01ioS4\O5!sv-Q4\Q!sA$k?S4]!%Hd&!sF+9Q4UQ4[Q!s\19!s\%Q4]!%&2P3>!}s&<!}s9!}&$9!}sa=!}s+;!}sC?!}se;!}sO@!}sV!t{+;!wP8<!wP-p!{m$!'5R5!v5$!vk%!s_+>Q1UQ2E!$S:0!yH$^O1O1S4_O1O2S4`Q4[!$V0'5!siB;O1S4aO1S4b!sd%cQ4[!%%E,!sB%dO2S4e!ssD!s%%PO1S4fO1S4gO1S4h!${Q%4i!t$1!sZ/3mO1S4j!u=%!'1T$4lO2S4m!tBG1!%#4$4n!$Ul'2S4o!t<81Q2h!$V8'4pO2S4q!t1J!w0$r!t1/s!vI2hO1S4tO2S4u!sz@!wo$!sh$v!sh-3QO2S4w!s`@3P!s`'x!vk:2?O1S4y!uV%zO1S4{O2S4|!s}=24O1S4}O2S4~!s{;OO1S50O1S5!vX%52O2S53!tz>8O1S54O2S55!xe;!'7;'S56O2S57!su=3O!ul$58!sr;!'1q&!$[f32S59!s~=5!tL$:O2S5;!t%$NQ2ZO1S5<!sZ:!wk$5=!{0=11Q2B!tP3>!tP;]O2S5?!tH&1!w+$@!sR:!vB%A!tH%Q!',a8!xf%!vq%BO2S5CQ2WO2S5DQ2\O2S5E!t':!zt$5F!|A:!#3f$!uC'G!xd>;O1S5HO2S5I!vA:3!}[+S5JO2S5K!zX>3!t@%L!v?'1!s%Q!'-p@!tT'M!w7;!{J$NQ4[p,1S!vW;lO2S5O!uc-!yd%P!#3[E!#48+O2S5Q!wC:11Q2C!t~/RO2S5!t^<dO2S5T!z^=!sr1UO2S5V!tz@!~}$5WO1S5XO2S5Y!#3&:!'4m+5ZO2S5[!vv;!xe$\Q4[Q5C!xk>BO1S5!|/$^!v}/!tS$_!u%@4z!tU%`O2S5a!sc/!s8$b!tg;!u,$c!wN:22!uV,!w'$!#;U=50!xB%f!sr-4}O2S5g!w~;{O2S5hQ4[Q2U!#>l-!s|-4k!s|%!#<6-!v?%j!&8q0!s$M!#D8O!%sb%3A!#D88?!t}$!#D8`!%sh'3@!#D8B!%shd3!%shN3E!#D8^@Q!#Bt>AQ!#BT$!#B@3AQ!#Ak$!#A=3AQ!#@n$!#@K3AQ!#?|$!#?h3AQ!#?S$!#?G3AQ!#?2$!#>a3AQ!#>N$!#=}3AQ!#=j$!#=G3AQ!#=7$!#<`3AQ!#<M$!#<E3AQ!#<:$!#;h3AQ!#;]$!#;U3AQ!#;J$!#:i3AQ!#:^$!#:>3AQ!#:'$!#9`3AQ!#9P$!#8P3AQ!#8E:AQ!#8:$!#8-3AQ!#7g$5!sX6T!s?$V!s?5Y!s?$[!s?5!#5s8AQ!#5`$!#5T3AQ!#5<$!#503AQ!#4}$!#4Z3AQ!#4J$!#4>3AQ!#436AQ!#3{$!#3o^!t3-B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V<B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V;B!{V8B!{Vb!#<EO!&%L%3!&%L83C!t_$!#<E`!&%L'3D!#<EB!&%Ld3!&%LN3I!#<E^D!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O;E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O:E!#3O7E!#3Oc!t1-F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;<F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;;F!{;8F!{;`!#;bO!&71%3!&7183!#:{$!#;b`!&71'3H!#;bB!&71d3!&71N3M!#;b^H!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34;I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#34:I!#347I!#34a!t/-J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx<J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx;J!zx8J!zx^!#;+O!&Co%3!&Co83K!t[$!#;+`!&Co'3L!#;+B!&Cod3!&CoN3Q!#;+^L!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q<M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q;M!~q8M!~q`!t,-N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z]<N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z];N!z]8N!z]\!#:NO!&O=%3!&O=83O!tY$!#:N`!&O='3P!#:NB!&O=d3!&O=N3U!#:N^P!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V<Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V;Q!~V8Q!~V^!t'-R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB<R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB;R!zB8R!zBZ!#9pO!&ZN%3!&ZN83S!tW$!#9p`!&ZN'3T!#9pB!&ZNd3!&ZNN3Y!#9p^T!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;<U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;;U!~;8U!~;\!t%-V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#<V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#;V!z#8V!z#X!#9:O!&e{%3!&e{83W!tU$!#9:`!&e{'3X!#9:B!&e{d3!&e{N3]!#9:^X!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x<Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x;Y!}x8Y!}xZ!t#-Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd<Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd;Z!yd8Z!ydV!#8\O_!#8\%]!#8\8[!tS$!#8\`^!#8\'\!#8\B`!#8\d\!#8\Na!#8\^\!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}]<]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}];]!}]8]!}]X!s}-^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI<^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI;^!yI8^!yIT!#7~Oc!#7~%a!#7~8_!tQ$!#7~`b!#7~'`!#7~Bd!#7~d`!#7~Ne!#7~^`!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B<a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B;a!}B8a!}BV!s{-b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-<b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-;b!y-8b!y-R!#7HOg!#7H%e!#7H8c!tO$!#7H`f!#7H'd!#7HBh!#7Hdd!#7HNi!#7H^d!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#<e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#;e!}#8e!}#T!sy-f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk<f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk;f!xk8f!xkP!#6jOk!#6j%i!#6j8g!tM$!#6j`j!#6j'h!#6jBl!#6jdh!#6jNm!#6j^h!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d<i!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d;i!|d8i!|dR!sw-j!xP;j!xP;j!xP;j!xP;j!xP;j!xP;j!xP<j!xP;j!xP;j!xP;j!xP;j!xP;j!xP;j!xP;j!xP;j!xP;j!xP8j!xPN!#64Oo!#64%m!#648k!tK$!#64`n!#64'l!#64A40!#64dl!#64M41!#64^l!|I;m!|I;m!|I;m!|I;m!|I;m!|I;m!|I<m!|I;m!|I;m!|I;m!|I;m!|I;m!|I;m!|I;m!|I;m!|I;m!|I8m!|IP!su-n!x5;n!x5;n!x5;n!x5;n!x5;n!x5<n!x5;n!x5;n!x5;n!x5;n!x5;n!x5;n!x5;n!x5;n!x5;n!x58n!x5L!#5VN43!#5V$41!#5V8o!tI$!#5V_42!#5V&40!#5VB4!#5Vc40!#5VN5!#5V]40!|-:41!|-:41!|-:41!|-:41!|-:41!|-;41!|-:41!|-:41!|-:41!|-:41!|-:41!|-:41!|-:41!|-:41!|-:41!|-741!|-N!ss-2!wr;2!wr;2!wr;2!wr;2!wr<2!wr;2!wr;2!wr;2!wr;2!wr;2!wr;2!wr;2!wr;2!wr;2!wr82!wrJ!#4xO7!#4x%5!#4x743!tG$!#4x`6!#4x'4!#4xB8!#4xd4!#4xN9!#4x^4!{k;5!{k;5!{k;5!{k;5!{k<5!{k;5!{k;5!{k;5!{k;5!{k;5!{k;5!{k;5!{k;5!{k;5!{k85!{kL!sq-6!wW;6!wW;6!wW;6!wW<6!wW;6!wW;6!wW;6!wW;6!wW;6!wW;6!wW;6!wW;6!wW;6!wW86!wWH!#4BO;!#4B%9!#4B8!sB$6!#4B`:!#4B'8!#4BB<!#4Bd8!#4BN=!#4B^8!{P;9!{P;9!{P;9!{P<9!{P;9!{P;9!{P;9!{P;9!{P;9!{P;9!{P;9!{P;9!{P;9!{P89!{PJ!so-:!w<;:!w<;:!w<<:!w<;:!w<;:!w<;:!w<;:!w<;:!w<;:!w<;:!w<;:!w<;:!w<8:!w<F!#3dO?!#3d%=!#3d8;!tC$!#3d`>!#3d'<!#3dB@!#3dd<!#3dNA!#3d^<!{5;=!{5;=!{5<=!{5;=!{5;=!{5;=!{5;=!{5;=!{5;=!{5;=!{5;=!{5;=!{58=!{5H!sm->!vy;>!vy<>!vy;>!vy;>!vy;>!vy;>!vy;>!vy;>!vy;>!vy;>!vy;>!vy8>!vyD!#3-O!&&3%4!&&384?!tA$!#3-`!&&3'4!&&3B4!&&3d4!&&3N4!&&3^4@!zr;!%}V;4!%}V:4!%}V:4!%}V:4!%}V:4!%}V:4!%}V:4!%}V:4!%}V:4!%}V:4!%}V74!%}VD!sk0!%x^;4!%x^:4!%x^:4!%x^:4!%x^:4!%x^:4!%x^:4!%x^:4!%x^:4!%x^:4!%x^74!%x^B!~PP!%x>%4!%x>84C!t?$!~Pa!%x>'4!%x>B4!%x>d4!%x>N4!%x>^4D!zW<!%sf:4!%sf:4!%sf:4!%sf:4!%sf:4!%sf:4!%sf:4!%sf:4!%sf:4!%sf74!%sfB!si0!%nm:4!%nm:4!%nm:4!%nm:4!%nm:4!%nm:4!%nm:4!%nm:4!%nm:4!%nm74!%nm@!}qP!%nM%4!%nM84!}2%!}qa!%nM'4!%nMB4!%nMd4!%nMN4!%nM^4H!z;;!%it:4!%it:4!%it:4!%it:4!%it:4!%it:4!%it:4!%it:4!%it74!%it@!sg0!%d{:4!%d{:4!%d{:4!%d{:4!%d{:4!%d{:4!%d{:4!%d{:4!%d{74!%d{>!}:P!%d[%4!%d[84K!t;$!}:a!%d['4!%d[B4!%d[d4!%d[N4!%d[^4L!yx;!%`&:4!%`&:4!%`&:4!%`&:4!%`&:4!%`&:4!%`&:4!%`&74!%`&>!se0!%[1:4!%[1:4!%[1:4!%[1:4!%[1:4!%[1:4!%[1:4!%[174!%[1<!|\P!%Zi%4!%Zi84O!t9$!|\a!%Zi'4!%ZiB4!%Zid4!%ZiN4!%Zi^4P!y];!%V8:4!%V8:4!%V8:4!%V8:4!%V8:4!%V8:4!%V874!%V8<!sc0!%Q?:4!%Q?:4!%Q?:4!%Q?:4!%Q?:4!%Q?:4!%Q?74!%Q?:!{~P!%Pw%4!%Pw84S!t7$!{~a!%Pw'4!%PwB4!%Pwd4!%PwN4!%Pw^4T!yB;!%LF:4!%LF:4!%LF:4!%LF:4!%LF:4!%LF74!%LF:!sa0!%GM:4!%GM:4!%GM:4!%GM:4!%GM:4!%GM74!%GM8!{HP!%G,%4!%G,84W!t5$!{Ha!%G,'4!%G,B4!%G,d4!%G,N4!%G,^4X!y#;!%BT:4!%BT:4!%BT:4!%BT:4!%BT74!%BT8!s_0!%=[:4!%=[:4!%=[:4!%=[:4!%=[74!%=[6!zjP!%=;%4!%=;84[!t3$!zja!%=;'4!%=;B4!%=;d4!%=;N4!%=;^4\!xd;!%8b:4!%8b:4!%8b:4!%8b74!%8b6!s]0!%3i:4!%3i:4!%3i:4!%3i74!%3i4!z4P!%3I%4!%3I84_!t1$!z4a!%3I'4!%3IB4!%3Id4!%3IN4!%3I^4`!xI;!%-p:4!%-p:4!%-p74!%-p4!s[0!%%w:4!%%w:4!%%w74!%%w2!yVP!%%W%4!%%W84c!t/$!yVa!%%W'4!%%WB4!%%Wd4!%%WN4!%%W^4d!x-;!$|~:4!$|~74!$|~2!sY0!$x,:4!$x,74!$x,0!xxP!$we%4!$we84g!t,$!xxa!$we'4!$weB4!$wed4!$weN4!$we^4h!wk;!$s474!$s40!sW0!$n;74!$n;-!xBP!$ms%4!$ms84k!t'$!xBa!$ms'4!$msB5!$msd4!$msN5!$ms^4l!wP8!$iB-g01lK!v>'g01m^!vWC!+x$3!vd%!+zg$O!/+~%g01o2S5kp,1SQ!'DL$lQ1]O3g01oR!sp&3HWF!yQ%1\!v/$2Q4bO1S5mO!/31-!+|[$!s5'!sO&!s%25m!'7Z+n!s,%!-J#$2g020a!t?;3O!/-q-!,H|$!s5'!+{R%2fO2S5p!sq&!z;$!sq5]Q3W!se%3W!+|2,:O1S5qO2S5rO2S5s!si$3>!w$^Q30!-N4'1Rg024US5tg0251S5ug025\S5v!sL-!uK&]!z/,S5wg0264S5x!{B&5vQ2GQ1^g026YS5yQ30Q1]g027;S5zQ1D!'F=%{!tI,!vZ&!sD&!t%,|O<Q2jg027US5}O1g028AS5~Q!s3'aS60Q1D!s3$9?S61!s3+]S62g02:AS63!s;':lS64g02;KS65Q65g02;kS66g02<KS67!z$$2=6S68!tu+69g02=YS6:Q!s<&!tm+6;O4g02>@S6<O7g02>`Q!t;&Q66O2S6=g02?Bf0f2Q5zQ2ag02@4S6>O2S6?Q1K!s9&Tf0f2O2Q6>O3dg02A@!tM%f1O3O4S6@i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;Q5wf0i2<7__arith!s<$<O4i2=7liafas!sO%=Q1RQ5tQ5u!w{$!wT&2~Q4[O1S6A!x\&!{@'N!'Su$6BO2S6CQ!x_4Q5y!xA5|Q6AQ6B!xJ&6BO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q62!vg,4Q!wr$Q66Q!wh$Q6;Q!wS+!sv$4Q6<O7Q6=Q6@!v@%!v4%!v'&6Cf0!ux'!um%O@g02A_g02BfS6Dg02CBS6E!w;$DO2S6FQ30g02CbQ3!/_Q%2sp!|f1O6S6Gg02E5S6H!s`%!{~$]O4S6IO4Q6DQ6F!v-+6GQ6IO4O2!#6F$!/hg,p+055!#7[$!#7R$!#7O$6!/Q4+4nO1S6J!/Q/$6KO2Q1Tp,1S!#8:&!s];fO1S6L!s]&M!s]$Q5PO1S6N!s_>b!sW&O!sW&SO1S6P!t8@!y5%!s\$!/W`%5VO1S6R!s\=54!sW&S!sW&!z0$T!sW=6B!sW&U!sW%2UO1S6V!uxAjO1S6W!s_&X!t8&CO1S6Y!s_@2@O1S6Z!s_&[!t@&\O1S6\!t@A^O1S6]!s_&^!t@&!tU$_!s_>`!sW&`!t8&EO1S6a!t8@3!y'$!ws'c!s_&RQ4e!'Ti$6dO1S6e!t|AyO1S6!/XD%6g!sj,m!sj&hO1S6i!xjA!uS$j!sj&k!sj,q!sj&lO1S6m!tVArO1S6n!sj&o!sj,u!sj&pO1S6q!wyA2O1S6r!sj&s!sj,w!sj&tO1S6u!sjA!{R$v!sj&w!sj,|!sj&xO1S6y!sj72QO2Q2^O3!vF<iO1S6z!t&&{!t&%!'Z/$5_!t,&|!'Yd$6}O1S6~O!#Bx1!s$5!#FvN5!'vK%5!'vK855p+05!'vK`5!'vK'5!'vKB5!'vKd5!'vKN5!'vKV!x8/8Q!#6wA9Q6MO2Q!#6Y69Q6OO2Q!#6C69Q6QO2Q!#6$69Q6SO2Q!#5j69Q6UO2Q!#5T69Q6XO2Q!#5669Q6[O2Q!#4p69Q6^O2Q!#4R69Q6`O2Q!#4<69Q6cO2Q!#3k69Q6gO2Q!#3B69Q6kO2Q!~q79Q!~[$!~H79Q!~2$!}w79Q!}a$!}N79!}N:9Q!}8$!|rI!sy1:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV=:!xV::!xVK!#6HO=!#6H%;!#6H8!s'$8!#6H`<!#6H':!#6HB>!#6Hd:!#6HN?!#6Ha<!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O==!|O:=!|OM!sw1>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9=>!x9:>!x9I!#5`OA!#5`%?!#5`8=p+05<!#5``@!#5`'>!#5`BB!#5`d>!#5`NC!#5`a@!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2=A!|2:A!|2K!su1B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt=B!wt:B!wtG!#4~OE!#4~%C!#4~8Ap+05@!#4~`D!#4~'B!#4~BF!#4~dB!#4~NG!#4~aD!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m=E!{m:E!{mI!ss1F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW=F!wW:F!wWE!#4DOI!#4D%G!#4D8Ep+05D!#4D`H!#4D'F!#4DBJ!#4DdF!#4DNK!#4DaH!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P=I!{P:I!{PG!sq1J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w:=J!w::J!w:C!#3bOM!#3b%K!#3b8Ip+05H!#3b`L!#3b'J!#3bBN!#3bdJ!#3bNO!#3baL!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3=M!{3:M!{3E!so1N!vu=N!vu=N!vu=N!vu=N!vu=N!vu=N!vu=N!vu=N!vu=N!vu=N!vu:N!vuA!#3$OQ!#3$%O!#3$8Mp+05L!#3$`P!#3$'N!#3$BR!#3$dN!#3$NS!#3$aP!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn=Q!zn:Q!znC!sm1R!vX=R!vX=R!vX=R!vX=R!vX=R!vX=R!vX=R!vX=R!vX=R!vX:R!vX?!~FPU!~F&S!~F9Qp+05P!~FaT!~F+R!~FCV!~FeR!~FOW!~FbT!zQ=U!zQ=U!zQ=U!zQ=U!zQ=U!zQ=U!zQ=U!zQ=U!zQ=U!zQ:U!zQA!sk1V!v;=V!v;=V!v;=V!v;=V!v;=V!v;=V!v;=V!v;=V!v;:V!v;=!}dPY!}d&W!}d9Up+05T!}daX!}d+V!}dCZ!}deV!}dO[!}dbX!z4=Y!z4=Y!z4=Y!z4=Y!z4=Y!z4=Y!z4=Y!z4=Y!z4:Y!z4?!si1Z!uv=Z!uv=Z!uv=Z!uv=Z!uv=Z!uv=Z!uv=Z!uv:Z!uv;!}&P]!}&&[!}&9Yp+05X!}&a\!}&+Z!}&C^!}&eZ!}&O_!}&b\!yo=]!yo=]!yo=]!yo=]!yo=]!yo=]!yo=]!yo:]!yo=!sg1^!uY=^!uY=^!uY=^!uY=^!uY=^!uY=^!uY:^!uY9!|HP!-5o%5!-5o85]p+05!-5o`5!-5o'5!-5oB5!-5od5!-5oN5c!|Hb`!yR=a!yR=a!yR=a!yR=a!yR=a!yR=a!yR:a!yR;!se1b!u<=b!u<=b!u<=b!u<=b!u<=b!u<:b!u<7!{fP!-0M%5!-0M85ap+05!-0M`5!-0M'5!-0MB5!-0Md5!-0MN5g!{fbd!y5=e!y5=e!y5=e!y5=e!y5=e!y5:e!y59!sc1f!tw=f!tw=f!tw=f!tw=f!tw:f!tw5!{+P!-&q%5!-&q85e!wr$!{+a!-&q'5!-&qB5!-&qd5!-&qN5k!{+bh!xp=i!xp=i!xp=i!xp=i!xp:i!xp7!sa1j!tZ=j!tZ=j!tZ=j!tZ:j!tZ3!zJP!,}:%5!,}:85i!w8$!zJa!,}:'5!,}:B5!,}:d5!,}:N5o!zJbl!xS=m!xS=m!xS=m!xS:m!xS5!s_1n!t==n!t==n!t=:n!t=1!yhO6!,w]%5!,w]85m!vV$!yh`6!,w]'5!,w]B6!,w]d5!,w]N63!yha60!x6<61!x6<61!x6961!x63!s]12!sx=2!sx:2!sx/!y-P!,r&%6!,r&861!ut$!y-a!,r&'62!y-C!,r&d6!,r&N67!y-b4!wq=5!wq:5!wq1!s[1!$v$966!s[,!xLP!$u+%6!$u+865!u:$!xLa!$u+'6!$u+B6!$u+d6!$u+N6!$u+a68!wT:!$p-,Q3qQ!/1iY6!,fA%6!,fA86!vr$!,fA`6!,fA'6!,fAB6!,fAd6!,fAN6!,fAV!/1E\6B!w3&@!w39>!vL$!w3aA!w3+?!w3CC!w3e?!w3OD!w3W!/1E[6F!w3&D!w39B!vL$!w3aE!w3+C!w3CG!w3eC!w3OH!w3W!/1E[6J!w3&H!w39F!vL$!w3aI!w3+G!w3CK!w3eG!w3OL!w3W!/1E[6N!w3&L!w39J!vL$!w3aM!w3+K!w3CO!w3eK!w3OP!w3W!/1E[6R!w3&P!w39N!vL$!w3aQ!w3+O!w3CS!w3eO!w3OT!w3W!/1E[6V!w3&T!w39R!vL$!w3aU!w3+S!w3CW!w3eS!w3OX!w3W|Q3}g02EU!t=$!vD$O2g02F7S7!#Dx$D!s@-3g02FZS71!sT/O2Q!s7%T!u%%2Q2aQ!sc/!t&$T!#ImQ!#}a%6!#}a4aQ1=f3Q1!2&_=!,ju$!2%{672!%B>$7!sg;2!s5-!s>-5W!ss5!s{,!%Kq%75n010!s#$20!0->%!z#[!$#N'6!$#NB6!$#Nd6!$#N/S76O1S77!z,A!$#TT1!y%,!tC$UO3S78g02G7S79g02GXS7:g02H`S7;!uS&Yg02IfS7<!x{$g02JjS7=!uv$cQ1Dp,1S!s0%Q2E!s9'!/\q&!s=$!uZ+!&+t/!sQ&+06W!s1,VQ2jQ1DO!1}C'O3!{Y$KGS7>!s0$LNS7?g02MQS7@O4S7AO3S7Bg02NUS7Cg02O]S7Dg02PeS7Eg02QmS7F!-6^5!s%V6AO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^g02S5S7_Q5Z!y7%`Q2VO2S7aQ2\Q!%Wh&7_Q1]O1O4S7bQ2cQ7:Q7CQ!ut%!so%cO1S7dQ5ZQ4[Q7EQ7^Q7_Q5d!s{%eO4S7f!s`%g02T=S7gQ2lg02UES7h!t-'!t6/i!sT+V7S7jg02W?S7kQ7D!t,-X!t,%l!u&&mQ2!%ec$1Q!2,0%7nO3S7oQ7kQ7^Q5XQ5`O3S7pO2S7q!u@-m!ud:r!sJ'j!si$!uW$52O3S7sQ!sl%t!sl-dQ5]!uv$lO4S7u!s@1`!v81`!u1%vO4S7w!sP'i!t=1!ua-2T!sV%x!ua&yQ2\Q!uT%z!tX&{!t>-y!uF:|!t84gQ2lQ7hQ!{1/!x<%}O1S7~O1S80O1S81!sI&!s4%2O1S83O4S84Q2jQ7:O1O3S85O3S86O3S87O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@g02XES8A!~y'!~[$3DQ5[p+03g!%c2$p-0!~l$!%aw0g02YZS8BQ1Df1O2S8CQ!%g1+Z8S8D!%b-6g02Z\S8E!%bJ8!%ba?9g02[@S8Fg02[gS8GQ1DQ13O2S8H!%bn%S8Ig02\JS8J!sp7f3O6S8KO7S8LQ2yQ65O1Q8IO8!%cN:i2>4__x1pB012>i2?4__p!s4%?S8M!v7&1!2GC&0O2S8N!v+%O!s:&!s3$!-Z<+12>!s+$?S8Qf0Q3Fp,1S!%uU$3!%d_$i2@;!%gW%_de!%h;$@S8R!%g^%!%fE`9!%fE+3DO2S8S!%fHB!/D?%DO2!%fP&!%fN$S8T!y4+!s%%!v%$!y=7\nS8U!tM$!tz%f1Q!s612!s6&!yc%2O2S8Vf2!sE'O4O4O4S8W!uZ+!yq<]LS8X!uv8!z0:!y>:4O6S8Y!vj@g02^0S8Z!u-$HQ8SO3S8[Q8F!v}&2\O2S8\!v}&O7!tPR5O6S8]!x<A!t=$g02^SS8^!vn$!%p;$`O2S8_Q10Q3i!~}%`!tU+O7!{_,D!vHO!ynA!%q\'2!s%O1!s%Q5n!#D`<!s$IS8aO2S8b!vV%_6S8c!vg$G!wx$?O2S8d!|,'pO2S8eO3!#3a'f!wr;6O6S8g!vx-!w|EQ!ww%!wl%4gO1!t6+O8!#4=<!#45&A4__x!#D4$A!#4;$i2B4__p!s:%Bi2C4__p3!s4$C!}W2g02_YS8hQ1df!0GA%f0!~l&i!zu$O2Q1df3Q1\Q8iQ3k!#ES$!#5=%8aQ2>f2!v>$O2S8jf5O!sm'2!sm&k!%|/+!uR$2O2!#5W'!#5]0A!#5c$!s+$B!s+$Cf0Q3lQ1\Q3hp,1SO2S8lQ3Cp,!%rm$Sp+04Fp+04NO7!#4?,@S8m!#5y%!#434Q!#:;+!{FX8H!wz$!~K'!y8%5ZO2S8nO3S8o!y;+p!soBoQ6:Q8[!~u,!xY@Q!#9T&f0!wm%!tB%qO2S8rQ1^Q8qQ8i!v~&12>f0!vQ$1!v6/O:Q1}Q5~!2-I$8sQ8s!#K{&?Q8sO1S8tg02`3S8u!#>E%Z!#L8$g02a3S8vQ!#JI$\Q!#JDXY!#JD8XQ!#JO-!#JD4Q7>O3Q7?Q7@O4S8wQ7aO2!z^%!1Q,'O4g02b7S8xQ8s!#<m$y!#qM%Dg02bYS8zf0O1Q8vQ8w!#Bo'2O3S8{O2i2D2bs!w1$DO2eQ!#M9+Q7AQ7bO4eS8|Q79Q7:Q7BQ7fQ8?g02cVS8}!sQ+!&<+&Q5ep+01eg02ddS8~!y:$e!v%$K!s2%f0O3i2E1z!tA$E!zmH!yeA!zP2dO2S90O3S91g02eBS92Q91!#=yA!z%-!27n$!z#$!sq$3Q93O3!yr=Q5k!uY$!~L%rQ54Q2G!&$X$94!~~$95O2g02eiS96Q5eQ95!}[I!#::O8I!#6qR2YO1O3S97!}o'98O7S99!#;c+!#ExWQ8F!w6/!sS?91!~h$!tb+<O3S9:!#=>+8!~xH8N!#7L&@O2S9;O2S9<!#Eg'Q1Uf1!x9&=O2Q1^Q9=!wt&5HO2S9>!#7B/!xT+!&<>%S9?!#3P/3O6O8Q1}Q!#3L-8tQ!#3?2!|}'!tG$@Q5Z!}j$4[O4Q!}V,Q!}Q1eO2O3!#X%%!}C7fO4eS9A!}C-iQ8>Q5{!st'v!sM$!~@'S9BQ9BO3!sn4i!sn$C!sn-qQ8=g02fLS9DQ5_!s%$!/Q7&!s,&fI!#9Q~!#9Q5XO2S9EO3S9F!z`+G!ygBF!#9Qa!tB$!y+$I!y@$H!#9QCS9!0b$$!/mD$5_O2S9KQ1^Q5_!-Kz&3uO2S9LO2O2e!vdJ9G!u0E9I!#4C=9KeS9M!#6\t`O2S9NO3S9O!wz$[!#6WL!#BD%!si%P!vw$!u7>1\Q5bQ9LO2eS9QO<Q8h!si%!{L'mO2S9RQ7nO2!s<-^O2S9!-S<%9T!#Bt&Q9!-Rj%9U!s4$R!#Cj%!|r6q!|&$V!|&-rQ8<Q!#Uu5_!#Uu$8RQ8TQ8mQ9J!#?M$!~wJm!#=`5!~y%8{!~b>r!tn$W!tn-tQ8;!#WK/!x]7!#Pj$Vf!#S3'O4!#9_CX!~$V!yE%!#Jp$HQ8eO3S9X!s-&Y!yH$!#WY$!2vv%2S9Z!#8yG!t#%9ZQ8SO3Q8FQ9X!~C,!#O4u8b!t30Q8Y!t6/!v8e!#S#%DO2S9[O3S9\!|p'2O2O3S9]!#5i+9ZQ9E!#M3'!vFJ9N!vF%!s7&\Q8nO3S9^!#<L,!#<NB!#Ms-!yq,!}>+2>f0!#P1$9_!s-&`f!0n%'f1Q3DO2Q9_!#MO31!#MO%f3O2!su02!v/&a!u|$Q1Uf3!~$&b!s}+3!~#$!}|$a!#<D$!#MpCf0Q3lp,1!&@F'1Y!#MR$5!#3x/!#3g2dO2S9c!tY%!#3Q&!#3F%c!tH+!}V4t!}V$d!}V-uQ8:Q!#GR-!&j>%!#3H$1mQ!#GM%_Q!#GM+_f0O3!#GHj9FQ92Q!#<4'!#G&J9HQ9H!#Fx>S9eQ5kQ5_Q95O2Q96!s1%!#F[^!#ETh!#>n+f!#>nF!#EIQ!#E34!za$gO2S9hQ1^Q9gQ!#E'4Q!#DvZ9@Q5]!#DkEl!#DkAu!zW$i!zW-wQ89!zW0!&ja%Q5bp+01i!zW'b!zW-b!zWpO!zW$O!zWSPQ9P!#NQCb!zT,b!zT~!zTMO!#M&HO!zQh`O2S9j!#L^%j!zNs`!zNFv!zNBw!zN$k!#L;08Q!#K]/{Q87Q9DQ2U!#KX~!#KXJ2TO2S9lO3S9m!#3h'n!x=Bm!#KX`!tB%oO2S9p!x:$o!#KXEq!#KX,2UO2S9rQ1^Q2UQ!#KL+9MQ!#G}7yO2S9s!#G}$!#;<1s!#G\<{!x;$t!x%-|Q86!#G\52U!#G\2q!#G\Oy!#G\X|!tn$u!z'15!z'0!#yC+!$Qc%!#SV&81O2!s1'3!#B{$v!t/384O4eg02gcS9w!sw%O2S9xO6!s$;g02hDS9y!sl/!#{]%bQ8@O3O4S9zeQ9zg02iKS9{!sB$!tD'ZQ8wO3S9!#|C&84!#|L3!#|^'{!sA4!#~3'!#~f'!$#1'!$#\'q!s\4f!to,!#|e'!s$9S9}O3S9~f0O4Q!uZ+ZQ8wQ9~O4S:0eQ:0g02jYS:!$17$!$UY&]Q6KO2S:!&Kz=6]Q6MO2S:3Q6NO3S:4!sG6OO2S:5Q6PO3S:6!sG6QO2S:7Q6RO3S:8!sG6SO2S:9Q6TO3S::!sG6UO2S:;Q6VO3S:<!sG6XO2S:=Q6YO3S:>!sG6[O2S:?Q6\O3S:@!sG6^O2S:AQ6_O3S:B!sG6`O2S:CQ6aO3S:D!sG6cO2S:EQ6eO3S:F!sG6gO2S:GQ6iO3S:H!sG6kO2S:IQ6mO3S:J!sG6oO2S:KQ6qO3S:L!sG6sO2S:MQ6uO3S:N!sG6wO2S:OQ6yO3S:P!sG52!ws$QQ2^O3S:R!sh6{O2S:SQ6~O3S:T!sh6LO2S:UQ77O3S:V!sG5!&X?%YQ1RO3O2S:WQ1Tp+06!#dT$:X!sY<[!sY+Y!sY&X!sY%ZQ5tO2S:!xT$\O2S:]O2S:!xB$_O2S:!x'$aO2S:bO2S:!wq$dO2S:eO2S:fO2S:!wd$hO2S:iO2S:jO2S:!wW$lO2S:mO2p+01UQ:1Q:4Q:mp+01Q!s4$6Q:lp+01M!s4$8Q:kp+01I!s4$:Q:jp+01E!s4$<Q:ip+01A!s4$>Q:hf|!s1$@Q:gfx!s1$BQ:fft!s1$DQ:efp!s1$FQ:dfl!s1$HQ:cfh!s1$JQ:bfd!s1$LQ:af`!s1$NQ:`f\!s1$PQ:_fX!s1$RQ:^fT!s1$TQ:]fS!s1$VQ:\p+06!s4%XQ:[p+06R!s4$ZQ5tp+06QQ1R!$%L$!s$G!x',:2Q1TQ!#r/']!#r/P76Q!#qh'YQ!#q~-!#qsB:nQ7^!$GU+!t[&3!t[&:n!$6],:O1O2S:o!sT45!sT7R!sT%p!sT47!sT7U!sT%q!sT49!sT-`!sD4;!sD-x!sD4=!t87B!t8%r!sT4?!sT-_!&hl$:s!sL4A!sz7!#iM$:t!sT4C!sT-d!sD4E!sD-!$:6,4d!#w4$VO2S:u!s\4G!s\:l!s\-v!s\4I!s\:p!s\-w!s\4K!s\:t!s\-!w>5M!s\93Q!s\-y!s\4O!t::{!s\-z!s\4Q!wV1yQ:sO2S:{!sO4S!sO1m!sO&|!sO4U!sO-FQ7~O1S:}!sL4W!sL,81!sD4Y!sD-3!sD&5tO2!s$KS:~eQ:~eg02k4Q:n!#8{%cQ6E!#|,$l<S;0O2S;1Q!&v,$;0Q6JQ7^O4Q2cQ!s=0LQ:o!s=51bQ:p!s=6!#~L$Q:q!sB554Q7`!t/6BQ7x!s=6WQ:r!s=6ZQ:s!s=6]Q:t!t]6`Q7d!sT6bQ:u!s=6fQ:v!s=6jQ:w!s=6nQ:!u-7rQ:y!s=6vQ:z!s=52PQ:{!sT6zQ:|!uE6QQ:}!s=6YQ81!s=6[Q83O4Q2jQ;1O!#FT;!s$5S;2O3S;3eS;4Q;3Q:!$d'$CQ1^p,!/LZ5!s%~!s%K5o!$8/C;5!sIC!s$CS;6O1S;7O2S;!/a~$!s%$!1X2$EO2S;9Q1^Q2EQ!sJ%:O2S;!153$dQ3f!v]$!#<f%1N!3bv$;<O2S;=O2S;>!sv0!$02'[!$V+/;?O2S;@Q1^Q;?Q1NQ;5O1S;AO2S;BO2S;C!sl/p+06ZO2S;DQ1^!s3$Q!sQ%!t{$F!sQ3YO2S;G!sQ&Y!sQ&HO2S;I!#Cz$;JO2S;KO2S;LO2S;MO2Q:1Q3CQ;8!#W[%8MQ!$F=1m!$F=&!#]\%!$JW=!$+V]KQ98O7S;N!$<YIH!$Fm+!ws%!#]^&!#mUG!#mO'df1Q9;O2S;PQ1^f1!ss$!$II4f0Q3C!v/:O4Q:1Q;;Q;M!s/$9Q;:!vCy!v0AeQ8FQ!$MF'Q8KO7S;Q!vmI!#aB%\!vbYQ1\Q3pf0O!0kh$;R!|b'>f1!#pJ$;S!vt;A!#od&51!y~~!y~/!#_HE!$3C'O7S;T!vaI9\Q6:Q!zE^1\f0!1aW&;UQ1^Q;S!zM=!w9$!vZ$O2S;V!vd;!z[&>Q;L!~H$fQ;=!~H3g!'?{'+04R!wL~!wLR!#ce%d!'9J'!$HVK!~{/<!se,!wYY!tO$2!~|&<!{-;f!vc>!wK&CQ;K!s/$@Q;B!$;r_I!~4O!#gU+;!$KQ,!#foD!$9w$!#l%&!$ph+!$9K1!#;,%]O!$oN$O2!up/p+06P!uu&FQ;J!s/$DQ;E!zB2!#:Q$\Q1cO2!s0$p+06Q!zI~!zIO!$=c/0Q1aO!$O:,!zQWA!zQRS;W!zT0^f0!3}8%!zT&A!zT7S;X!#3-$!#>[$\!vx=!wg&IQ5t!s/$GQ;H!wg8[!wg+[!xH%!wg6Q;WQ!tH1[!sY=O4!#X~1!#@a-g02mDS;Y!#Xb%^!#XbP;?Q!#XW'ZQ!#Xm-!#XbB;ZQ7]O2S;[!#tW$;[Q;7O2!#D_1;YQ;ZQ7cO2S;\!sO&\!sO>}O2S;]!sO&]!#4F$!sO8~O2S;^!sO&^!yD%!sO780O2S;_!sO&_!sO>2O2S;`!sO&`!sO'!#QG0S;aeQ;aeg02nHQ;!vP$6E!$v<$O2S;bQ6H!$vJ%7]Q;7O4S;cQ2cQ!s@0c!s@&d!s@4}Q;<O4S;e!s@4~Q;AO4S;f!s@380!s@&g!s@42!s@&hQ2jQ;bO1S;i!#Lp0jO2S;keS;lQ;k!zX%eQ5teg02oQ!yh&_!$RUY\!$RU8[!z/0!y|BQ;iO2S;meS;nQ;mQ:1g030ZS;o!#nU%^!ts&`!tsZ]!ts9\!t~0!{qDpQ6Hg031bS;qQ2aQ7kQ!$tv$7nO3S;rQ2lO4S;sO4S;tQ1dQ!u6-!sc$Q!s^&s!sP&uO4S;v!sP?p!sP&wO4S;x!sP?o!sP&yO4S;z!sP?z!sP&{O4S;|!sP?!$u+$ZQ2TO3S;}Q6>O4S;~O4S<0!s^EXQ5dO3S<1!s^%<2O4S<3!s^D2T!$vD$<4!s^&5O4S<6!#Ns$<7O2S<8O2S<9O2S<:O2S<;O2S<<!#N}$!#Q#'2RQ5[!'F;$<=!$hu$<!1Z^$Q1UQ<=!#|,%>O2g032hQ3UO1S<?!sg&3VO2S<@g033MS<A!'G-'<B!sG&5_O2S<C!#IS&!sB$!$G#$]Q6|!$:M0S<EQ<AQ2U!sN&F!s\'UO2S<GQ!s_+2X!s_3HQ<A!u>'!tH'[O2S<I!s\,<=!s\1g034>S<JQ1!$|[%<KQ!'^X%`O2S<L!t<'VO!'^q&!tf%!0\u/S<!#A%'!s\$OQ5tg034fS<P!t$%f1O3pB0000i2F2HapB012FS<QQ!sS$Q<D!#<v,FS<Rg035J!}l$54O2S<SQ!23/%]!s7$!s1'lO2S<T!tZ1UQ!uF%3?O2S<VQ!u;+3?!u;+3@!v\3W!tX'!u$$3?!u$,!tz'X!sH&!ss&!sh/!sF$Y!tF&5qO2S<Z!tF,5q!tF+5r!tF3[!tF05q!tF5\!tF0!sh0!sF$]!uf'jO2S<^!uf-j!uf,k!tF3_!uf1j!tF5`!uf1k!tF3aQ<A!'Pb'<b!sN&4|O2!z-,6x!tF3c!s\$!'R+%<!#<_&4w!s\0t!s\3e!s\$!'SN%<f!s\'u!s\0p!s\3g!v8&2fO2S<h!v8,2f!wX,!s\4i!v802f!v85j!wX1p!v83k!tF&1bO2S<l!tF,1b!tF+1c!tF3m!tF01b!tF5n!tF0!sh0!sF$o!vD$!'XD%<p!vD'm!vD0h!tF3qQ<AQ!0/Q&<r!uL'C!s\/5D!s\3s!t:$!'Xl%<!tb'4q!t:0l!s\3u!s\$!'Zz%<v!s\'e!s\0d!s\3w!$|</1!$R-;!s+-!$|6&3!$|0%3O2S<xO4S<yf3!$RS+S<z!$|i33!$R}+3!$|_1<{!#MDC!s=9!#P}L!$Rn$iO2S<|!$Nc$<}!#]1&!$R7A!t3G!#NN-!4;[&O3S<~!t24IO8S=0O8!$SUY8fQ8]!$|Iy!uA$<|!#`@'!$y_K!#U/18\O3S=!$hk&O8O8S=2!$ReHi2G4__x!$Fz$G!#XP%B012B!zj3!}c&Uf2!$P4%!{P+f2O2S=!%@'%S=!0Q1%Q1dQ8jf4!#KY%!sO$4O2f6O2S=5!su,3!$<m%!|90=6!~p-!$RT-G!#R:$!s+$Bf0Q3F!$Rc-Q<=fEp+04jp+05FO8!#Pz$i2H8__sat25!$yN$Hi2I!s8'!sJ%Ii2J!s8'!vK%Ji2K!s8&6!%/E$Ki2L!s8'!$@%$Li2M!s8'!#XF$Mi2N!s8'!#RH$Ni2O!s8'!'oW$Oi2P!s8'!$TZ$Pi2Q!s8'6!s8$Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8'!u&%Ti2U!s8&7!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8'!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_4cstr!s4$_g036;S=7!#FH'=8!2PP&DQ2WQ1]O3S=9O1S=:!s<&5[Q1UQ1rQ2WQ<=O2Q5k!sd,;!%G^+S=<g036\S==!sF,>Q<M!#S7+=;!#:w$=;!sE$!zT'S=?g037CS=@!s`,AQ1^!t`&2S=!$:d$!s7$!sk%\Q=;!sB$!sk,Cg037jS=D!sk,EQ=9!u=&<=!uS$!sS'Fg038PS=G!sS,H!sS,=;Q5[!sS,I!sd$!s=$1DQ=7!#EH+=J!v],54!v]&KO!%J=&,1S!v[&54Q2R!s^-LO2Q5l!v\/MQ==!sG-N!#?`&!s4$OQ1dQ<TQ1^Q5l!s:$!un,PQ=@!s_-Q!sK$!tZ$!~z%!s4$5l!vT%!++y$!sd-RQ=D!sd-SQ=K!u{'L!vP0TQ=G!sO-U!sO,5lp,1S!sP,V!sa$D!t:$Df5Q5zg0396S=Wg039\S=X!uO'O2Q=OeO1S=YQ!$w;%^f0!sA&S=Zf=Q5zQ=WQ!sY%!yK%Q<MeS=[O1S=\!#5S+8!yq$f8!x;&!yL$^!#c['!#>V0cQ5}g03:=S=_g03:iS=`Q1Dg03;RS=aQ1DQ4VO2S=bQ!s?'<;S=c!s1&d!s-%=E!#ym&=dQ!s\%3!v9$eO3S=f!sa%!s?&!+,$'S=gg03=cS=h!sl%>!vI%!s_$i!sm'0O2S=jO3S=k!#V6$g03?5S=lO2!#@d&O3S=m!#@iHVO4f3Q<zO4!$l8-S=n!#v#v!#<'%G!vc$^O2S=!%1Z'=pQ8]O7S=q!#>-C!s=8g03?aS=r!tcU<~Q92Q69!#=Z&6S=s!#>JH<}Q92!#>J$g03@ES=t!sw&8HO3S=uQ=oO3S=v!#hA+!#A@Yg!#iYAZ!tF$|!$o2+!%&a'=w!#jFK!$WB07nO2!ss&!$\%&S=xO8S=y!$lWO!#@h@dQ=3f3O2S=zQ=9g03@hS={!#33&|!#3K%!$kl$ZO2!#9d'f2O2f!{~$}!#3b&Q1df6!~O$Uf3!$mA$!#wy$!s:+!#Yz'!t-'~!#A0-!#A#DCQ1^f!#:=$S>0f;p,1Sf<f2fAp+05?O8S>!$Y-/i2`2H!#>K$`i2a2H!#=U$ai2b2r!s>%bi2c2q!s2%ci2d2H!#=C$di2e2H!#=a$ei2f2H!#>#$f!sh'g2H!#>]$g!s+$3i2h1q!s1$hi2i2H!#?4$ii2j2H!#?R$ji2k2H!to%k!tc'l1H!s1$l!#ln%!#DI%Q8vQ;pQ7aO2S>2!%?f'\Q1UQ>2!vg,O2eg03AES>3Q;pQ;rO2eQ2ap-0g03BJS>4!#_S%;sO3g03BgS>5!#_t,g03CkS>6!sL-S>7O4Q!sv%>7O2!%bI,101eQ;teQ:1Q;vQ<<!#_i+5c!#:a%N!tf$!#t_a!$'BQ^!#{+V!$'1'1UQ;S!#IO%!zH4!$'/13O!#w>n!$&>K]!~e0!u]QU!yM&;S!$uO%>!u]:!$&$,3!#tY4!zZ5dO2S>8!#M$&!zZ&8!t3,O2e!y]&7s!zU+Q!zP,uO3Q!zK0Q!zF,uO3S>9!zF,9!zF6v!zF%xQ<;Q:1Q!#et$5b!tJ$S>!$3Nc!%XZ+9f!#zJI>;!t=&8OQ9h!w'5S><!$8m/oO3S>=!w0/S>>!yjc!$8TI!%1d$!#9Q+>?!ymQPQ1\!$nF&S>@!|G9C!u`0A!yjE^O2S>B!$v~$>CO2S>!%3,%Q>B!$~e$!t>%E!ys-p!ys7w!ys>wO3S>F!ys,F!ys6x!ys%zQ<:!#5;+6}!{O+6|!#7'+Q<?Q<@Q<BQ<EQ<FQ<HQ<KQ<NQ<QQ<RQ<SQ<UQ<VQ<WQ<XQ<YQ<ZQ<[Q<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ<dQ<eQ<fQ<gQ<hQ<iQ<jQ<kQ<lQ<mQ<nQ<oQ<pQ<qQ<rQ<sQ<tQ<uQ<vQ!#_KD!#^;~!#^;$<|Q9EO3S>G!#\|2!#\w/!#ZBJ!#@PE!#Z:,X!#K{$!#Y|&!#Y@Z6|fFp+04ip+05E!#Y@&!s+$!#=C$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$_Q=7!#tP'>HQ!#Uc+_!#Uc+6|!#Uc%!sN'I!#R,,>JQ==!sA,K!#U^/>I!#U^$>I!#U^0>LQ=@!s[,MQ!#UN-!s[%\Q>I!#Qx0>NQ=D!s[,O!#Tt+6|!#Qw->PQ=G!sN,Q!sN,>IQ5_!sN,R!s_$!s=$1DQ=JQ=MQ=NQ=PQ=QQ=RQ=SQ=TQ=UQ!#RG0Q=YQ=ZQ=\Q!#Q-:!#Nn,!#N:D!#M;ZQ!#LHJ>GQ92Q!#L#6!#Itn=zQ!#IY'9bQ!#IA,!#HhNQ!#HC0!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!sJ-!#Gk%!s+$!+U;$i!s+$j!s+$k!sz-!#GO9mO2S>S!#GO1S!#GO/!#8~&o!#8~6y!#8~=yO3S>T!#8~+T!#8~5z!#8~$|Q<9!#8~+2]!tZ+2X!#8~4!#8x$!#9+$!#8~~!#8~~!#8~flO3S>U!#8~~!#8~82T!#8~h2X!#8~~!#8~h!$,d&>V!#8~+2U!#8~+2X!#8~$!sN+W!#8~-XQ==!sA,Y!#8~0!+f_%>W!#8~1ZQ=@!s[,[!#8~0!$-_%>W!#8~1\Q=D!s[,]!#8V+2X!#8~/^Q=G!sN,_!#8~,WQ2U!sN,`!s_$!s=$!#8~p!|?&!#c4%DHS>a!#b3/4XO2S>b!s:1!t{$c!s:'c!s+$dQ=bO3S>dQ=e!$9>%=_!sI'k!sR4!so%YO2S>eO3!sE&>d!sN'eQ=h!s/$iQ=gO3S>fO3O3S>g!t#%l!{X$!#c+'!#c%E5!#c%$5!sC;BQ1Df4O2S>h!sM$!#|\,f!s~A<x!sW1!t2B5O2S>i!t23O4!#4PY!#c0V!%NN%!ud$j!#c;2>k!#c;I|!#c;'Q!#c6$>j!#ei&rO2S>lO3!$#&&jO2S>m!$Q1-!#cFX=p!%wL:!u0$n!#}{E!#@^aU!#@^:!#97V>m!wC0!v3Z!v0:8O6S>oQ!#f6/=xO8!s$'!#9}Li2m4__x4!s4$mi2n4__x5!s4$n!#:A?!#B{$KQ!#e_'>p!#54$f!#eW&54f5!%S5$!#C9+5Q!#f--4Q2T!#f--3!$#f$!#f'+!sv$5Q1]O3Q1df:!#@7$f5!#f855!#f82!s+>!#<$6m!s+$n!#<42CQ>0f5f;f4!#fG%:!#fI%22!#fN$!#<2$!#E-~!#E-CyO2S>q!#E-1q!#E-7z!#E-6{!#E-={O3S>r!#E-+r!#E-5|eQ:1Q<0Q<8Q!$t:$<IQ1\Q2U!tM&!u'&!$HE$2S>sQ!+w3%3E4S>t!tH+6TQ4WO4Q6>O3S>u!#ey&Q1!%Lm~!%Lm?!%~^+>v!#]BAm!#d-0!%LpYZO2S>wO2S>x!{?&1!vS&y!%L}5!%rR+oO2S>z!t-$!#fv&:1Q>sQ>u!vc&!v`3!#:?%!ve+!#rV@n!uT$l!#4|&!uP:Q>s!&8z0g03F4S>{!xQ+5[Q4W!#c}l>v!#c}J|!#c}+>x!~h4?S>}Q!#cm0!#cj~!#cj,!#vP%o!&6H&tO2S>~O3S?0!#joUS?1!#d'/1UQ>w!s{$!#jr9S?2Q!#c{0!yE&5ug03GCS?3!&FT'4!$Np&!%+s%!tz$?4!,$%+?3Q2GQ1\g03G]Q!,$'54WQ1t!,,O&!sd$5!,$-e8FQ>~!zXC?4!zX'S?6!,$%&S?7Q1=!#4M&[g03H?S?8Q1<f0O2S?9!#JU$?9Q1UQ5[Q2GQ4WO1S?:O2S?;!}E$+05if1g03HiS?!~-'5[Q!sm%1O2S?=O2S?>!sp$=Q?;O2S??!#5l$!s<+!t-%1!$`B%S?@g03IPS?AQ?>Q??!sO4Df!$H=$6Q1tO1S?BO2S?CO2g03J9S?DQ?>O1Q5xQ!#=B%^!sY0^!s=&?DQ1^f1f0O2O1i2o1y!sH$o!sN%S?E!u#$=!wx&!u>%FQ?;Q?Cg03JWS?GQ!#>Q11!$]:$!t;-!s19U!sS&!t%$g03K=!s7%g03K`Q1U!td&4O2i2p1m!s]$pi2q1!#?}$qS?HQ5[!s%$!tk$5[O2Q?:Q?Bg03L!&Zv&!s%%2G!zV$!tW82<!sg&2Gf0O1O!%T<$6!zi&?5O<S?IOBO<O6f0O4Q?@!#ji~!#jiS!u[-!$K3=<y!&G{-!$1;/?J!$1;v8oQ8FQ!%u|I9ZQ6:Q?0!#<%'!#GSY!t`AbQ8F!%tx%<|!%x&$?K!#=t&?L!$I}1!%_d[!ujP!%_H,O8S?M!#\/U!#Hc/dQ1\Q8q!%t~$^f1Q1UQ8q!#6i%N!#Bi,!%u%$3!&CR&?O!$I?+f!%u8$1^f3Q8k!#XF,?P!#Gg?!%t_&2sp!#5R%JO2p,1SfHp+04lO6S?Q!#9_,!#\e~!#\eKi2r3Hx!#8g$rO2i2s2Hx!vx$!&>[$6O8!$te2Q!#x7%ZO2S?R!#H?+B!#C-$?S!#Fs,!#Fh&Q!#Fc,1TQ?RO1g03LiS?TQ2>Q2T!&6$%!#Fz%!#I%%!#Ha/;}O4!#I14~!#I1=~O3S?U!#I1'?U!#I14<0!#I1$3Q<7!#I1&!$$1$e!#I11X!&9C$?V!uG85_O1S?W!#I4,?X!#I4~!sH$!%u|B1!#H_[9hQ1\Q9=!#H@5Q!#H34?VQ?X!#H3f9E!u$$0!#@YCV!#H30Q!#H--_Q4WQ!$'$~!$'$/!&'-%FQ!#F1$Y!#F1WZ!#F129g!#F1@[!#F12!#CM/_Q!#C>1_Q!#C6$\!#C6,Q!#C1+_!#@g%]!#C#&\O2S?^!#C#%]!#BV,_!#C#,_Q?AQ?]Q?^!sJ3!#Bj$`O2Q?DQ?]!#Be?!#B@'?FQ?\Q?`Q!#B0^?HQ!&@T%!#AI$_!#AI&Q!#@Q0_!#@Q~!#@Qm!#@&x9F!#@&TY!#@&4!#=Di9H!#=D/9H!#=D%aO2O2Q!#<bBQ!#<A~!#<AX!s+$r!#Gn%!#<46!$5E/d!#]:'!||$!#9U8>CO1Q!#;q$5d!$/i$!#;q><1!#;q5<2!#;q<<2O3S?b!#;q+b!#;q53!#;q$6Q!%5\$1dQ<GQ>:!#;i'!$}{$2S?c!u:56V!#;a-dO!#]o~!#]oH!%~J+?eQ>?!#]ET>yO2S?fQ>@!#;gDcQ?d!#;ggl!u1$N!#;gCc!#;g<2U!#\oo?e!#;+Jg!#\o+?f!#:t6h!#\o~!#\oB9m!#=Y%i!#=YWj!#\d3y!#=Y@k!#=Y>2U!#=Y12U!#=Y%l!#=Y72U!#=Y%m!#=Y&lO2S?n!#3[%m!#=5+2U!#=Y,oQ?AQ?mQ?n!sJ3!#=Y$p!#=Y%m!#=YLlQ?p!#=Yb2!tQ$!#W;%U!#=Y9o!#=Y~!#=Y~!#=Yhm!#=YTi!#=Y|o!#=Y0o!#=Y%q!#=Y~!#=Y~!#=YC!#8Q$?SO2Q>E!|t&c!#RI8S!#=Q+`!$4<$!#=Q?4!#=Q65!#=Q=5O3S?!#tO+?!#tO5<6e!%|e5g03MI!sz/!%FP$!s}$O2S?sQ;sQ2cQ?sQ;u!s/'w!s/'y!s/'{!s/'~!s/&<2!s/'5Q2jQ?s!%ka4S?tO4S?ueS?vQ?uQ79Q6E!tK$0Q1DO2S?wQ2<O2S?xQ?xQ6EQ!s7$p-0f0!sM+p-0f1g03NRS?y!'C:%6HQ1=Q2<Q!&94'!%DS$f!%DSYc!%DS8b!s1,aQ!%DSBf1O2!#h/$f!#fM%t1si2u1kn200112o00012112t12u!s:&2!s:'o12q!z?$2S?zQ6H!v$%Q6H!u{%!%ED$O4!&;]+S?!wX%x!sS7dQ5ZO4Q4[O4S?|!sN=^!sN&WO4S?}!sN=m!tK4~!tK@]!tK'@0!sN@`!sN+1!ts@X!ts'@2!sN=y!ts3@3!s{?2T!s{+4!{#$xO1S@5O3S@6O3S@7O3S@8O3S@9O3S@:O3S@;O3S@<O3S@=g03OWS@>!zP&1U!$ym&2WO2S@?!%EN$@@!s@$>Q2RQ2>Q3E!%oj,@A!sR&BQ@?O2!s@/CQ<>!#s^'2G!uJ+1S@Dg03PbS@E!#<$%@DO2S@F!#EMf!#si$6;!#EMB!#uq-!u&'!#E_0S@G!$}T&!uY%!$R8+p!$}A+2W!uo%!-%x%!sP%!$R:-@J!$}A&!sB%!$R;0@!$R;%@!$R;1@L!$}>&!s\%!$R<0!s\%\Q@!$R<1@N!$}6&!s\%!$R=,@?!$@=-@P!$}6&!sO%!$R>,@Ip!$}6-@R!sa$D!t:$DQ=8Q=<Q=>Q=?Q=AQ=CQ=EQ=FQ=HQ!%%/3Q!y3+S!$Cj+@A!vW-B!$Cj$!sN+T!vV/UQ==!sA,V!vU1T!vU&T!vU2WQ=@!s[,X!vT1!&JJ%@T!vT2YQ=D!s[,Z!v&-B!vS0[Q=G!sN,\!sN-TQ@A!sN,]!s_$!s=$!$CjZfEQ=[O1S@^!uk+f@!#@F$@!ui&S@_fM!sL&`!sL,H!sL%H!sL+a!$D^>!s%/2cQ5}Q!$De+!$Ci06AO2S@b!$Ci+!$Dy&>c!sQ-g!#9M'!$Db5!sn$7GO2S@c!sc,!$D9$!$D;'S@d!tX&!sh,!$E:$[O2S@e!s:1ZO2!sp'e!u-3>cO3S@fQ!%%M&!t1&!#3f&O3O3S@g!#w&7!$Cx09!s65BQ1Df6O2O4O4!'@g'!sV;4!sV&8!sV%!$E_3!t6C7!t6&3!s\:>iO4!sc<9!tC'O4S@h!#IWC!s=9!$DzJ!$DU%ZO2S@i!$E,;1aO2O3Q>l!$Dw,S@j!$Amp;O6!tzG4fO2S@kQ6:Q!%EG'O7S@l!t\D!s=9!$EWJ!&pu%!v=$@i!%'-$6;O3!vS3<~!vS'1!#<H'mO3Q@k!v[0n!#|uv!%0l/nO2S@o!#O'G@o!vm4p!vm~!vm$!vg+n!vb89ZO3Q@oO3S@q!#X}+!vR~Q1DQ3NO2S@r!vR'!zg:<O6!$L]~!wX%!}C/uQ@r!$O%M!t#@>l!$Lh9!vYV=1Q!&yG-8\O3S@s!z0H!xm&s!|Q%!sl+=1!$<a&!||$@mQ8H!|v&!%xD,!$M]$S@t!$MjV!s+$!$4`$ni2v4__x6!s4$vi2w4__x7!s4$wi2x4__x8!s4$xi2y4__x9!s4$!$7-$!$N:?!s%/!$N:'4Q!$N:'9O2f5!#As-u!$MY$=]O2S@v!$NG+2>Q1Uf6!$Mj$!#P<+!$NT'5O2f:!so/w!#?@+!#`t$f9!#?@'x!$OG/8!%6O16O2f;O2S@y!$OJ+dQ1ef?O2!s_+f:!sW,7O2f<!$Ox3;!$Ox&!#c3$f8!#K[%zQ1Uf9!s3&{O!$'a&@{!uM1!sN$Q2>f:!%C;$!&%1+O2!$PL6S@|!s;5!s+2!#[a6!$Pa-!6o2$!6o,$!6OR$y!#\,$!s+$Bf0Q1^fK!ve$!vy&=O2f7f=fDfKf6p,1Sf>fEfLf<f4fCf3fJf2fQp+02COCS@}!#Km,!zc%!$Q=%i2z3H1!#L4$zi2{3H1!%8p${i2|2r!%7]$|i2}2q!s2%}i2~3H1!$gH$~i303H17pB2130i313H16!s3$!$p^${i323H14!s9$2i332r!s?$33i342q!s2%4i353H13!s3$5i363H1!t:$36i373H1!sM%!%:#$zi382H!|p$3!tR%!$SJr:Q!#YfCa!#YfY^!#Yf8]Q!%wF-!%w;B@~!'L_8O2SA0eQ!s&'79Q?xQ?zQ?|Q@<Q!#T`'3sQ3p!'Ka%94g03R>SA!-Nl&9!sl$2!#S\l>j!#S\M!-:P$!s>$!#SW&A3!#vIH!#h3VXQ!%<#-!#8|F9^Q>j!%Eg%!#~q,!#vWC!#gn%_!#3^%0!&@d$A4!$8t$A!'Xv'QA5!%rv$9`!#3q%!$Ts%2sp!'Tj3!zd>@~!%:9$A6!'H1-O2SA7eQ!s&'!y7,}Q@;!y7+!{5$3D!$T8%?:g03SYSA8!$I[&:O2SA9!w\&?6!wn':!wn_!'XkB!$RJ$!$AD'SA;!w<J8rQ1\Q?NQ8iO2SA<!vr/!'X]5!vqB^O2SA=!vq+W!vq%>eQ!s&'!vq,~Q@:!}&,@@Q@CQ6}!#]r'@DQ@EQ@FQ@GQ@HQ@JQ@KQ@LQ@MQ@NQ@OQ@PQ@QQ!#Y@1>HQ>JQ>KQ>LQ>MQ>NQ>OQ>PQ>QQ!%,'1@SQ@UQ@VQ@WQ@XQ@YQ@ZQ@[Q@\Q!#VifQ@^Q@_Q@`Q!#V%L!#S=,!#PbD!#O@D!#N+D!#LOD!#K%~!#K%09E!#K%$!#Jh6!#Dsd!#Dk$!#Dc$!#D[$!#DSV@uQ@vQ@wQ!#C'4XO2Q!#Br,!#@~~!#@~$Q!#@?<!s+$!$,Z${!s+$|!s+$!sV%~pB2130p!#?h,!s2$!#?5$!#?H$!#?s$5!s+$!#@:$7!sz,!#?:~!#?::@~!'Lf8O2SA?eQ!s&'!#3c'@0Q@9!#=g3^!#=g$QA1QA2Q!#;~~X!#N2,!'Ho']O2O3SA@!#<<MA@!#<<dA4!2{C$AA!#<2+A!#<2dA6!'?E-O2SABeQ!s&'!wO,1Q@8!wO4a!wO~!wO?9NO3SAC!wGOC!wGi`O2SAD!wG,D!wGi`!wG0EeQ!s&'!wG,2Q@7!#@H4_!#@H$QA8QA9Q!#@%`!'_CB!$LB$!#@%,F!v`J9IQ1\Q?a!#@%%G!#@%YA=!$A#%!#?v'HeQ!s&'!vG,3Q@6!#?v22]!#?vbVQ>XQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q!%3{1!#?v~!#?vY!#mG$!#mP'!#o&'@b!#m42@f!#nc'!%4E>@c!#oO'!sj+!#n:+fQ!%45$!#nw/!#mn-!#AT~!#AT~!#ATfl!#AT~!#AT~Uf8!%,z$!#AT~!#AT~!#AT~!#ATly!#AT9IeQ!s&'!#5A+4Q@5!#8b3!$IM$!#8bj!'LMA!$GK$!#8b,J!#8bJpQ1\Q?!+'A$SAK!#8b\!$<8$!#8b'LeQ!s&'9w!vG%O2!'HM63U4SAM!#8u&!$4\&?{Q@=O3SANO3SAOeSAPQAOQ5zQ5~!$2_$AQQANO2SARQ1KQAQg03V:SASQ1hg03WASATQ7QQ6>Q2cQ2aQ2l!s/@jQ2a!#^B+SAUQ2cQ1?Q;0O1Q8xQ;0!'ww,AV!sD6e!#_G%!s<&!sJ8l!sJ1!s<&v!s`5j!s4'!#_~0SAWg03XTSAXQ26Q;2Q;jQ3TQ!#aPU_!#aP8^Q!#a[-!#aP4O2Q?tO5SAYO7Q!wd%ZdQAZg03Y`SA[p,2fxQ1hQ!wE%AUQAW!tv&?tp+06c!txT`!tx9_!u'0!tx5SA\Q7>!#cK$Q26!+[x%aQ28g03ZkSA]Q7_Q72O1SA!ul$;0Q7F!$7p%!s4$:q!s='d!sF,4V!sF+7FQ4W!s4,e!s=-Y!sK0Z!s4,`!s/'x!s/'!+Qn%!sT+7H!tO,|!s/&8!s8'83!sA'}!sX'v!s/'l!sA'r!s/'u!s/'y!s/'z!s/'!s\':s!s/'{!s/'w!s/'t!s/'!tz+FQ7!uP-!vT':o!s/'pQ2j!zu%3!s$aSA_Q2cg03\4SA`g03]:SAa!&\i%4W!'3\'A`Q!s=%5XQ4W!vk$`O1!sB3Z!sB']!sB%jQA!7Y''SAbQ2~Q8!xv$!&gG&!&gP'!&g?'!&g-'!&fu'!&fd';h!s/&!&fm'3!'9N$2Q;6O1O1SA!'7y&!sJ-!#G/&!sB734!s=84V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=86A!s=87G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9!xh97!xh97!xh97!xh97!xh97!xh97\!s=%!&n}0!s$cSA!|m%qQ;!#4k$qQ7s!s/'p!s/'o!s/'z!sS'!#5[$qQ<1!s/'!'>|$q!~<,!#Lr,SA!}i$!$SZ$;qO2SAhQ!&iP$!s|%7!'DO%!s=0s!s=9o!s=&jQAh!t<,iQAf!t2&?xQ;0O2SAjQ6H!s4%Q@3!#45-cQ!sB01Q7v!s=60Q7l!s=5?~!sp=?|Q7e!s=6{!#5Z1j!#;w2kO9SAlQ9~!#Bm%5zQ6Eg03^@SAmQ5~!'bK$2SAnQ6HQ!s9,Q!s[$O4SAoO2Q1KQAng03_ISAp!#>I+6>!#>L%!#@J4A\!#?='qQ!'cZ&8QAoO3dQ6?g03`JSArQ16f0O1Q16f1O!3~'$KQ16f2O1f1f0O!'og&?8f3f2O2!s/%!+GJ$As!#MC%!sI+2f1!sI%!$Uc$!sc%6f3O1!sA$!$,3&AtQAs!sB&4O1!t$$!sB&g03`!/^]&3f0n20!$[-&12!s-%0i392b2pB0139i3:2b1!s2$:pB012qSAuQ!uM4AtpB1139!s+$:pB1!sO$vf0Q1<Q27Q1TQ26O1SAw!$ei&6!w;%!uM$!sK%!uO$Q1<QAwO2O3d!%DM%lSAx!7tU&f2Q8~QAQQAN!s+$!#HQ&!$#V$d!$#VYa!#C28`Q!#C=-!$#VBAyf0O3i3;1l!vL$;SAzf1QAS!yc7qO7f0O6ON!+y7,dg03aLSA{QAyg03bQSA|QAlO1SA}!y>%dQ2`Q!$aU$!7r'$3cUSA~g03d]Q;2g03eeO2SB0QA}!#Y-$lO3SB!'jB+!yU%SB2!'be%!5m0%SB3!#Sz,3!tY%fhSB4!$`g%bQAyQAlO4!+zy:!5po%6!5po$SB!+z|+0!'Sk%!uJ$glSB6!uJ%B7O2O1g03hnSB8QAy!se$g03j5SB9!sJ&:O!,L/$O4!$2s&!+vv$!vT/QA{!xm&e!xmZb!xm9a!xx0!xmCB;Q!wm0!w<+!w3+!,gx%SB<!w32Q!w-+cQB;!w-@!,kZ%6!,kZ$SB=!w-4B;Q!vy%QB8QB;!s|&!vg9!,$LO!/lO%6!/lO$SB>!,$O,73!+~V%SB?!+~YW!/lI'6!/lIB6!/lId6!/lI/SB!6[r'!+~V:i!|D%!$VF'!x$%O!'1N-BBO!+~\40!z`3g!z`QB@!zA,c!s1,b!zLFC!zL=BAO3SBD!zC<eQBC!zC5!x^-!z%+C!z%/C!sb&!z%3!uw0h!}YZe!}Y9d!v>0!v3DEQA}f1!v35!xW+!5wc%SBF!v<<fQBE!}Y@!5{E%6!5{E$SBG!|6-!vV&E!vV/E!s|&!vV1!}QP!/q$%6!/q$$SBHQ!}=Z!/pf'6!/pfB6!/pfd6!/pf/SBI!}=Cm!}=%J!}=?K!}=8!z>+j!z>Zg!z>9f!s1,e!z>FLQA}f3!z>51Lf6f1O2QBJO3SBM!z;<i!u=&k!#3NQI!tv,g!u40!u%DN!~h6H!{8+4!{8'N!{8/N!ty%!{84!uk47!$~/$!xK$!5}a%SBO!ut<j!ut&l!x3Zi!x39h!v;0!v0DP!~\@!6&n%6!6&n$SBQ!vJ+!'v~&BP!vJ/P!sS%!vJ0!~ZP!/w@%6!/w@$SBR!~Z[!/v~'6!/v~B7!/v~d6!/v~/SBS!~ZB7!/w%ASBT!~W8!z/29!z/,70!z/'U!z/<m!z/&o!|}RS!yh,k!s1,j!ysFV!|}6R!yY+8!yY'V!yY/!vn$m!yY3!u=-n!u=%70!|FZm!|F9l!u\0!uQDW!|F?7!60%%6!60%$SBX!uk+!+#B&BW!uk/W!sS%!uk-!|DO7!1`{%7!1`{$SBY!|DZ72!|D'7!1`aB7!1`ad70!|D1Z!|DC!1`dASB[!|D8!yP'70!yP&2!yPZo!yP9n!s1,m!yPF\!{{6Y!y6+<!y6&!tx%3!}aR!'Vr,o!to0!tdD]!zM/]!yc%!zM0!z89!64E%7!64E$SB^!u?+=Q1T!#r8$B_g03k8SB`Q!s%$!sV%6Tg03l:SBaQ4!'%F%BbO3Q?WQ!s9&`O2SBcO3Q6V!s9'!yP'!63C/SBd!#5Q$!#O2$O4SBf!%A4+!w,/!tl2!w,+4!w,R!#Hw+70!w80!w,DgQA^!w,+g!v$%AbO3SBh!w0B!,{J%7!wX%SBi!uB+>QB_Q!v{/3Q6TQ!vk+!v`92!v`/!v]%!#={$!4`T&ef0O1QBfQAuQ!#^8&73QB!%[N&72!#^0173!#^0'B_!#^0/!#:P&M!sM$2Q!8a|%<!sj$dO3QB_O3Q8~Q1=QB_!sQ$!uz9!1aA%7!1aA1@f0!uv05!uvF4!uv3!us&i3<1bpB013<SBk!#Uc%O6!t`;!#zq%74!w\&l!tc+?!vL$!td-4!tdF3!w\5m!w\'!}I$!#7vQ6!v,$!uf%<SBng03m7!shC!{R%!02K7!wK$!t#,Q1]Q5[f0!$/}G!$7|@oQ92!&5/+!$/^E!z8$8qQ8qO3pB!$/V;CSBo!vTS7!wx&6!wx'g03n[SBp!uk'O2O<SBqg040?!vlb8!t:&7!t:'SBrQ!t8%6!#5l%sQ1`Q5_f0Q9eOCSBt!uFS8!zC$r!z6'g041`SBuQ!t$$!uB%vg043A!uBb9!{S,8!{S3SBwQBu!uP&7!uP$!#80%x!{e,7!#7}0yQ2U!ysg9mQ92!%]3+!ysK9oQ9o!ysCz!wSS!vC%w!~[,ByO2!w[$4^SB{QBx!s8%<SB|!}o$!5pUE79O8SB}g046;SB~!x5T!6<:+!6a9+p+07:Q5[QBb!wJ+>|Q>}!&w/-5KO!&}m08~Q2<Q4WQ2<!$O>%5[!&/''SC0!%ZY%012qSC1!$g6&1Q?2!&uL-!s}41\Q?;!&tp$C2eQ3TQ1@QBbO2SC3g047TSC4!#?,'C5O6!tW/g048dSC6!6s}F!ur%O8SC7!u0-!'Kp$qg049mSC8Q!+;4$1DQ3>Q2>!sd%O2O4SC9Q2cQ6F!sH+p,!5\#&!s>1!5N]1!sC2!5Aw0!sC3!55u/!s}3!5&W/!s`3!4wu/!sC3!4uf+V!#z:$6F!#@Y0SC:O3SC;Q5[Q?:g04;<SC<!uX&QC!yC$?!$AYIp!};E8r!}0=!,2B'[O2SC=eQC=e!tGHA;!tGEA<!tG@!zH$LO2SC>eQC>eO7O5QC6Q!yH%?:O3eQC3Q!zD$!$Pd7!%]d~!%]d+!%kX%!%]d'!'VO]?L!'U}M!+l]19ZO3SC?!$Na'!&h\ZSC@!'<158P!&2u$dQ?O!,O_%f2Q1U!&35$O!%&U2!%^i7!s+$BSCAf0Q3lQ5!#6Z&WQ3Vp+02;!&L8$!,OC/OESCB!8uJB!#;Q%:!#;Q&O8SCCQ!#7Ei!t'&;!#>u'CDQ5_QBc!#7S+;Q!'/\05L!#7SD_!#7S,E!#7S/!%RS&?ZQ?[!#7S/L!#7S5\!#7S%G!#7S'cO2SCHQ!#7N%`O2SCI!#7N0!|S'_!#6u1QC8QC9QC;!&&S$Q!#3z0!s9$9MQ9K!~`JF!~`FG!~`B\!~`&JeQCJ!~`0_!~`'HQ!uV$!ta%C@Q!yv<<p+050!yv5K!yvFQCD!#B?&O8SCL!ytn!yw&<!#CO3CMQ2U!#L#2!-AL/SCNO2SCO!zI+?gQ?h!zI0M!zID2U!zI-P!zI0Q!s}'jQ?k!zI0M!zI6l!zI&R!zI'COO2SCS!zI&!tz%T!zI8!tR,!zI42U!zI4!s9%!zBG9n!zBE9p!zB>9re!s&$!{WHJ!{WFK!{WBl!{W&UeQCU!{W/!%vC$3eQCSQ!vd$!{WE=p+051!{W5V!{WHMQ6VQCO!{W%Wg04<JSCX!#dZL!0$>%7!0$>$SC!#dZ[!0#|'7!0#|B7!0#|d7!0#|N7!0#|ASCZ!#dW2fHQCX!vZD@!vZ&>!vZ&[!#X<'I!$/[+!vkX?!vk+=!vkCA!vkK!90Q,I!+cp-1LfIQ2LO2!w#0=!w#1SC\!sZ5!-S/'!w</1LfK!#q?,B!wBC]!wB'!#[d/=!#[dE!1|5/SC^O2O3SC_Q:1!ww;!2#0%7!2#0$SC`!ww+HQ73QC_!wx]>!sd$:!tf&O<SCa!sl$!#Qc@QC_O8SCb!xI9!2#Q'SCcQ2FQ!96U&!vH0C!#A%+d!#:3+e!vN6!/{@/SCfO2SCgO3!97I6!y_;SCh!yb3HO3SCi!y10H!+{Z$CjQ1TQC^O1O3SCk!sI3QO2SCl!+|g$Cm!}p1o!yT&!2%35SCnO2SCoO2SCpO2SCqO2SCrO2SCsO2SCtf8Q:1QCaQCsg04<dSCu!x8UB{!#Z=+<!#Z=+QC^O2SCv!xX,f4Q1C!~=T!t6$f0O<SCw!v3+!ug$!}@1f!6xe3SC!&n2$]Q1Vf2!x8%yQ1!9J,&!#d`/Q1cO2SCz!94G3!9F';3pO6SC{!u=1Q1u!yU$f4O;SC|!8H[I!uc+D!zd%1wf5O1Q1x!s,%y!s,%zf5O1O?SC}!#\T%1{!9NW$!9#n+SC~!sB'|f7O!8zz/SD!$Ll&1sf8O!8z}/SD1!8qQ1p+07G!t~'f9O8SD2!7{$$p+07H!#Ug'!uA&1SQ1zf:O1O6SD3!7x4-;!u?%!s,$y!s,%zf;O1O5SD4!$3V'7L!#vWUf!#5+/!#pg+H!s1,G!#pgCQA_fUO3SD5!#x<+K!tc&M!tcW=!tc9I!tn0!#rLBD6!#~c?!-Sm%7!-Sm$SD7!#7C'W!#mR2L!#8lAf!#>]02O3SD8!#8&'!}bQN!tH0M!tHC!-`1/SD9O2O3!#3T'f?!#3Q,!sB$<!#CkF!tL+N!tLC@!un3O8!|-$C!tQ,A!tQ-2NO2!s@$pQBufA!s;%!sE$2NO2O3i3=4HAF1pB113=i3>4HDI!s4%>SD:i3?3Hms!s6$?i3@4Hinv!s4$@i3A2HR!s2$Ai3B2HC!s2$Bi3C2Z!sX%Ci3D3Hsc!s3$Di3E4Elb!sA%Ei3F3Eh!s3%Fi3G3Ew!s3%Gi3H3HRZ!s3$Hi3I2HB!s2$Ii3J3Hs!tk%Ji3K3Hs0!s3$Ki3L3P15!s3$Li3M3HDI!s3$Mp!#8+$Dg04>:SD;Q1D!s%B!sJ%D;Q!sSG!s%;!se%!s%/!sA2!s2+!sn@g04?HSD<Q1?QD<O1!s-;g04@TSD!~T$!{cQ9Dp+09Cg04AlSD>frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@!9\+$f<f;f:f9f8f7!$Z~+f1f0OsO<SD?!#;}-9F!#;}0QD>fs!t|~!t|LO!8I>3SD@!#=V'QD>ft!tw~!twLO!7UU$DA!#?/'QD>fu!tk~!tkL!v`1!#@`$DB!#@`2!#@A89GQD>fv!u?~!u?LOsO;SDC!#ArQ9Ip+09HQ1wQD>fw!uA~!uALOsSDDO1Q1xQ!s-%y!s-&z!s-$O?SDE!#CQ'QD>fx!u-~!u-L!y\%!#E&,DF!#E&'QD>fy!tu~!tuL!ts%!#F[-G!#F['QD>fz!tu~!tuL!ts%!#H4-H!#H449L!}?+D>f{!u0~!u0LOsO8SDI!#Ie'9M!#Ie7QD>f|!u$~!u$LOs!#K>$J!#K>,QD>f}!tm~!tmLOsSDK!~c&K!~c&K!~c&K!#Lu$L!#Lu'9Q!#K8UQD>f~!uc~!ucL!#9v1!#L^&9M!s1,L!#NNFp+02[O3SDM!#NQ'9P!v?&R!v?Yp+01@!vD~!vDL!vB;N!vM0!#P,CN!#P,>9!2&=%9!2&=$SDO!sC-2]!#P019Q!#M@A!v]&A!vb~!vbO!#DV12O3SDP!#QgX9S!v#0R!v#IB!v+~!v+ROsSD!72O/SDR!#SL/QDQ!#SM-R!#SMR9S!v2IC!v7~!v7U!y95O!%x]$C!#Tp'!u-&D!u3~!u3XOsSDS!#V[,!w'&!-}C0!$yn%3=!s+$>SDT!s/$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mi3N7ds_slid!s7$Ni3O!s7$trm!s7$Oi3PBds_pending_buf_blk!sB$Pi3Q;ds_head!s;+Qi3R;ds_prev!s;+Ri3S=ds_window!s=+Si3T;ds_sel!s|,Ti3U=ds_high_water!s=$Ui3V;ds_bi_va!t}'Vi3W9!s;%buf!s9$Wi3X9ds_insert!s9$Xi3Y:ds_matches!s:$Yi3Z=!u_$atic_len!s=$Zi3[:ds_opt!s:+[i3\:ds_sym_en!tG%\i3];!s:&nex!t6%]i3^>ds_lit_bufsize!s>$^i3_8ds_depth!s8$_i3`!vX&p_max!s;$`i3a!s;+!tK'ai3b7!s;&!s7$bi3c!u~$l_coun!tH%ci3d>!s;%max_cod!tH%di3e=ds_d!s=1ei3f=ds_!sT2fi3g=!sl%tree_d!%0p$gi3h!s=/fc!s=$hi3i?ds_dyn_d!sV/ii3j!s?1!sX&ji3k!s?'l!sX/ki3l!s?1!sX&li3m=ds_nice!x,%!s=$mi3n=ds_good!s=-ni3o!w[$trategy!s;$oi3p8ds_leve!t<%pi3qA!x}$x_lazy!sh-qi3rC!sA&chain_leng!w{&ri3s>!{@'!s>-si3t<ds_lookahea!y8%ti3u>!z3'_sta!zK&ui3v!ts&!s;,vi3wB!sS+availabl!w\%wi3x=!tE'!ty,xi3y?!sY+!t]-yi3z!xz%ock!tG-zi3{!|f$ash_shif!s=%{i3|<!s='mas!};%|i3}!s<+bit!|C%}i3~!s<+!{E+~i408!}$%_!tQ$40i41!zs&!v'$41i427!u:&!s7$2i43>!~o,!sr'43i449!s>+!s9$4i45!s9$!tl+45i46!s9%!ti'46i47!s9%!sr+7i48!{L$ast_!$4K$B0148i499ds_metho!tm%9i4::ds_gzinde!}D$4:i4;9!s:$!u<+;i4<7ds_wr!}B%4<i4=:!#5s+!s:$=i4>>!#6/,ou!w-$4>i4?C!#6G1!ty+?i4@>!sC1!s>$@i4A9!#4T%u!u_%A!#^c~!#^cH!#bZ$i4B1dn0114B0101s114A14@14?14>14=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13Np+079p!$]w&2p+0!/9\$kp+06gp+06cp+06_p+06!,\w$p!/`{%5TfDf<f8f4f0OA!#n/%!#{k-O3SDUeO?Q:1QCbQCrf0!s1$hQCqQ!$%-'!$$s&g04CLSDVQ1hQCe!wE%Q2UQCgQ!s;&d!s;&5_QBc!s;%p+07C!s='[QBbf!+Tj0!#Mu$!&b</!%ru'gQ=jO3!&a]3!$8L+!-z:B!$I9Ac!s+$dQ9[!&Q[%!,Z?'!$J_X8f!-Ns1IO!-L`Y1\Q;Sf0!$Ij$8jf3O2Q=3!$I]?!'UY,f7f3p+058!-K50SDW!$Nh-!s%+Q!#n}-!wS2!+,c+e!wS/SDX!sP&DXQ!%wN6!&f;<4!+'^$!'^Q0!sO9>hO4SDYf4!sR,O4!xa`C?Q!+~U/!xVC!/$dP!+fCG!&at%XO2SD!-VZ$SD!-jG$!/$DD>!%pjA!so&!/#^O!uYP>o!uYG?K!'`q$D\!uNJ!&_p99!&gYB!t/&!/&Fe?L!tS;:!&aE/!ytF!'=V,!%}0]!%|j&B012Ci4C4__p4pB014Ci4D4__p5!s4$D!~'?!&Z@$0f1O2SD]f2!-XK%df!,+R$Uf4!-~y$D^!+$O'!+k%%D^!/#h+!sY%8!$Kw&>f4Q3pO!/#r$SD_!sa-9!sa$_!/$K85!sW&`!&\v$!tP'f5O2SDa!'@;0!$:O6!%~T:!/$U/pB114!s+%Df!/$a+Q3s!t@&]!s1%!/$k%!$;3%Q2Gf6O1f7f2p+050p+054!#6@$!'DD1!u&$5Q2Gf4!#XQ$!+aE$eSDc!$gc;TO3SDd!sn0!$NB'!$gC=!s]$e!s]0C2!$_Z+!$O,-!-Gx&f6Q2Gf5!th%f!'qM$1\QC0f6!#Tv&2q!#<m2!#8FAb!#<s0!sM2b!sM-g!#=B5O3SD!&wy3V!#8@'DY!,;F0SDh!#8-eD!$aD&SDi!~nC!#>`EDZ!#>`4SDj!#6XY!#8qF!tE'!#6D$k!s-$Q8FQ@!$r:+!&2ZEm!+x|'Dk!#5x'SDl!#5yY!tAAb!t60Q8gO7SDm!t9,X!x;[!uC,nO3SDn!uxNDnQ>~!x#2!#7=c!#6a4D]f3O2SDoQ1\!#5u$2D!,vm%Dp!-RL+D`Q3p!+zs$!#6`%D`O2O2SDq!#5~/6!-hz&7O2SDr!sg&Da!~>%5ZO2SD!#4|&UQDsQ1t!s|%!#6>Z!#Dg+!#oJ$!#5b'f3p+02C!#5_$9SDt!#4r0!tf%b!#3m'?;f5O2O!#4R+O=QDWQ!#5p+;Q><Q!#5`;!$eP/Q!#5P2G!$bJ+!#5P4Df!'eF$1\QCE!#5BD!#4@,!#3vD!#3ID!~iE!}&E!|9q9EO3SDu!|9Ou!|9~!|9&DoQDpQDqQ!{;5XO2SDv!{;,v!{;dQ!zl<!y?&?\!zl+!yn%!zl2?gQ?h!zl=!$es/!zl4!$e[+gO2SDw!$e[&fO2SDx!{&;2U!{&&P!{&~!{&~!{&qlO3SDy!{&Oy!{&~!{&D2TO2SDz!{&,z!{&}!y?'?l!{&'DwQDxO6O=i4E3Ha!yQ$4Ei4F3Ha1!s3$Fi4G2Hc!s2$Gi4H2v0!s2$Hi4I2w!s2%Ii4J2a!s2%JQ:1QCiQCpQ!-^n,fH!-^k$D{!-^k9fH!-^h$D|!-^h$D}!sD3OO2SD~!-^e$E0!sD3QO2SE1!-^b$E2!sD3SO2SE3!-^_$E4!sD3UO2SE5!-^\$E6!sD3XO2SE7!-^Y$E8!sD3[O2SE9!-^V$E:!sD3^O2SE;!-^S$E<!$^02iO2SE=Q?WO3SE>!sD3gO2SE?Q1TQ5bO1SE@O3SEA!sL3eO2SEB!sL$eO1SECO3SED!tS0`O2SEE!-__$EFO2SEGO2SEHO2SEIO2SEJO2SEKO2SELO2SEMO2SENO2SEOO2SEPO2!%Dk%!$]%$?!20v%=!t3%f0!x@-pB013<p+027QD{f@Q6KQ5z!%yy$Q6KQ2!#OG%O6Q:1QD}QEP!t&3M!t&16N!s|/3QD|f@Q6M!s|-M!s|2E0QEO!s|3O!s|2P!s|-1oQD~f@Q6O!s|-O!s|32QEN!s|3Q!s|2R!s|/kQE1f@Q6Q!s|-Q!s|34QEM!s|3S!s|2T!s|/gQE3f@Q6S!s|-S!s|36QEL!s|3U!s|2V!s|/cQE5f@Q6U!s|-U!s|38QEK!s|3X!s|2Y!s|/_QE7f@Q6X!s|-X!s|3:QEJ!s|3[!s|2\!s|/[QE9f@Q6[!s|-[!s|3<QEI!s|3^!s|2_!s|/WQE;f@Q6^!s|-^!s|3>QEHg04DZSEQQ1=QE!%RF0?!$7^PC!&Jg+7;!s1,:!$5qDERg04E8SESQA_Q2i!tq$1Q?WfDQ2iO!'+g$=Q?WO2SETO6QE>!v'&?W!uy/?W!uy'QETQ!$q{$iO2f0O6i4K1ApB214K!uq$AQEGQ!ul&!-^U&ERQ!tP&g!tP&E@fDQ2g!tP+E@O2SEUO6QEA!tP&E@!tP/E@!tP,U!tP&g!tP%!tK-DQEF!tK'B!tK4e!tK'CfDQ2e!tK,CO2SEVO6QED!tK'C!tK0C!tK,V!tK&e!tK0!yX2`!yX2a!yX/SQEEf@Q6`!yX-`!yX-!'iB2!s$'QCieQ:1QCkQCo!t@2!$Wl$!t@,C!{p/75QCjf@Q2L!t@,2L!zr2CmQCn!s|3!#4f12^!s|'fvQClf@Q2!#4c,2!#4c/2`Q2mfBf1g04F<f1Q2kQ2kQ6?f0O5O2i4L2HrpB014LpB0123!u_,SEW!s1'pB213=i4M4HAF0!w3$M!s:%!s2->i4N4HDI!sF%N!s:%!s2-!/+D$li4O4__rc!s@$O!u>$!$3'%!+P]$n211100001012!s/$0!%]T$li4P3Hf!t|%P!sSC!sy$A!sLG25!sL'0!sL-126000i4Q1e!tx$Qi4R5Haccs!s5$Ri4S4Hac!u=%Si4T4Hsok!s4$Ti4U3Hfb!s3$Ui4V3Hv!s3%Vi4W5Hpin!sk%Wi4X4Hsc1!s4$Xi4Y4Hsc!v^%Yi4Z3Hb!#}$$Zf0O1Q2xQ78O1!/#Q,!0#]'!-|/'!-|A'!-|S'!-|e'!-|w'!-}1'!/|P4!-}g'!/{Y66>Q7hQ81Q83O4SEXQ!/{%+EYO3SEZO3SE[O3SE\O3SE]O3SE^O3SE_O3SE`O3SEaO3SEbO3SEcO3SEdQ!/`P1EcQ!/VE1Eb!/100qQEaQ!/Lu1E`Q!/K?1E_Q!/@y1E^Q!/9Z1E]Q!/2D1E\!/2D2E[Q!/,S1EZQ!/'u1EY!s\0!v7,f0Q2xQ9vO1!/'\2EXO4eQ!/'L>Q!/'G9EdO!wD$eeQEeQ!/'B$!/'2'EXQ9}O3SEf!/%V5EfO4SEgeQEgQ!-b3$!-<G$!-:[$!'u|$!&br$!&b_&!&@-2!&bUC6>Q!&bU2EhQAWQ!&_B+EidQEiQ!&_=3!sN%!&_=0!&^,;Q!&^$%4O1SEjQA_QAbQAcQAeQAgQ!&Ky$AkO9SEkQEf!$KS%5zQ!&I\3!sF$O4SElO!&I\%Q!&IW1!u6&!&I;-El!&I;$Q!&EQ9!&C`5!sl'!&C`6QA{QAyQA|QEkO1SEm!&CV7QA~QB0QEmO!&CB'EnQ!&Bz3Q!&Bu0Ek!%pj2!&B[6QB6!tJ&o!%kT&!&BQ%QB9!s@&p!&BLIB;Q!u80EnQ!&@bB!ts5!&@H7!tk,!&@H&!tc:!%x{D!&@-05!&@-&EqO4Q!&=CBBC!uW5!&;vA!uW5!&;v7!uW-!&;v%!uW4!tR'EQEm!&:K,EnQ!&:4B!tR5!&9r7!tR-!&9r%!tR2!v{FHQ!vg%!&6m;BLQEm!&5B,EnQ!&5-?BN!u56!&3o7!u5-!&3o%!u54!t@+!&3R>BP!t@6!&1e7!t@-!&1e%!t@0!vMFR!vM&!&-c;EnQ!&-F?BV!t{6!&,/7!t{-!&+'$!t{3!&,//BW!s~6!&'B7!s~-!&'B%!s~-!uyFY!uy&!&$@CB\!ta6!%~m4B]!ta/!%}V%!ta0!sf/!%}<24O1SErQ!%|/+Es!%|/JBgQEj!tG%!%z`7!%zF/ErQ!%y\7Es!%y\/5QErQ!%y\%!wk$!%y\-5!%y\'Er!%y\=4Q!%y\+4!%y\$Er!%y\'ErQ!%x'$5!%x'3!%wi05Q!%w#1BnQBoQBqQBtQBvQBzQ!%km&B}QCBQCCQCKQCLQCVQCWQ!%K`CC!xx&!%HaO!%HG05!%HG+!%E3,!%DF4!%D+05!%D+,!%?&/Q!%>}V!%>`4CwQCxQCyQCzQC|QC}QC~QD0QD1QD2QD3QD4Q!%7U0D6!{Q5!%5k05Q!%5++D:pB113?!s+$@!s+$A!s+$!%0,$!%15$D!s+$E!s+$F!s+$G!s+$H!s+$!%/{$J!s+$K!s+$Lp!%05/Q!%00~!%00vQ!%0'DQ!%/~$D?QD@QDAQDBQDCQDEQDFQDGQDHQDIQDJQDLQ!$li0D!#:25!$iK35Q!$g,+!$^O~!s+$N!s+$!#SX$P!s+$Q!s+$R!s+$S!s+$!tR%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!&+N$!$XI$!$VD$!$Z7%!s+$g!s+$!$U;$i!s+$j!s+$!$T`$!#TU$!$`C$!$\%$o!s+$!$[|$q!s+$!$_0$!$Tz$!$W4%!s+$v!s+$w!s+$!$\z$!$Y2$z!s+${!s+$|!s+$}!s+$~pB014!#o\$!#p:$!#pM$3!s+$!$;{$!$;s$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$!xH$4!xH$!$RN~!$RNP!$RI~!$RI~!$RI~!$RI+!$R4$!#]~2p!#]v9p!#]n?p!#]fS!y@$!#]_~!#]_,!tl$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!~n$!#\k$n10213<12301021114Q1112q!ux$!#zW$!0h~P!1qe%6!1qe8!0iz&!0n:_!1qe'6!1qeB6!1qed6!1qeN6!1qeSei4[3AM!#4B$[i4\3AM!#4U$\!xc+0!y19i4]3AM!#50$]!sSE^3AM!#5c$^!sSE_3AM!#6>$_!z:7!sS1`3AM!#6q$`!sSEa3AM!#7L$a!sSEb3AM!#8#$b!sS?!#hM$c3Q1!tU%ci4d3Q2!ud%d!|qCi4e3Q2!tb%e!sSEf3Q2!tb%f!sSEg3Q2!xJ%g!sSEh3Q2!x=%h!sSEi3Q2!ud%i!sSEj3Q1!#;1$j!sSEk2Q!t#%k!wgEl3Q2!zm%l!t#Em3Q2!yk%m!sSEn3Q1!#=:$n!sSEo2Q!uU%o!u%Ep2Q!s~%p!sREq2Q!y-%q!tREr3Q3!sS%r!sSEs3Q3!y[%s!tTEt3Q2!uU%t!sS?!{l%u3A0!#n6$ui4v3Wao!s3$vi4w4Wlb!#n_$wi4x3Ww!s3%xi4y3US8!s3$yi4z3L7!xo%zi4{4L!#Az&{!uME|3L!#B7%|!sSE}4L16!sT%}!sTE~4L17!z%%~!sTD504L18!u,$50!sTE14L15!ui$51!sTE24L16!s4$52!sTE34L1!#36$53!sTE44L12!v2$54!sTE54L13!v2$55!sTE64L19!u\%6!z3D573L!#Gz$57!t%E83L6!w4%8!sSE94L1!#7O$59!sTE:4L2!s4%5:!sTE;2L!sR%;!uXE<4L10!u+%<!t$E=3L8!w_%=!sSE>3L5!w^%>!sSE?2L!t#%?!sRE@3L8!uW%!#|DD5A4L2!#;K$5!#E>Ci5B4L20!tW%B!sTEC4L21!uY%C!sTED4L23!xa%D!sTEE4L2!z:&E!sTEF4L2!w3&F!sTEG3L9!sS%G!y8?2!sS$H2G!u'%Hi5I2G1!s2$I!s^+0!s^82i5J3_H!s_%Ji5K3SST!s3$K!zREL3SPB!sS$L!sSEM3_H!tb%M!sSEN3_H!vr%N!sSEO2_H!sR$O!sREP3SSS!sS$P!sSEQ3RTC!sS$Q!wEC!#K<N2!4-}%2!4-}82[p+02!4-}`2!4-}'2!4-}B2!4-}d2!4-}N2!4-}Se!z['R2A!{t%R!{<?!x&%S2A5!sR$S!sRC!zR2!sL?!zKD!zEKT2A!{r%T!sREU2A!{q%U!zCp!1VV%2!1VV82>p+02!1VVX!9qY'!1VV'2!1VV'!9qY:!1VVd2!1VVN2!1VVSei5V3HHIpB215Vi5W3Hfl!s3$Wi5X3HKF!s3$Xi5Y3HIN!ww$Yi5Z4HOU!#6O$Z!zsE[5H!%D+&5[!y0E\3H!#6~%\!sSE]3HHD!sS$]!sSE^3HPV!sS$^!sSE_2HW!sR$!#T+D5`2H!#6}$!#T'D5a3Hsp!sS$a!{`CpB013Bi5b4HGR!v^%bi5c2MF!s2$c!t;Ed3_H!#3c$d!sSEe3_H!#3d$e!sSEf3_H!#@f$f!sSC!y8Eg3_H3!ss$g!sSC!sL$J!sLG3C!srH!#=NC!sL$!#5ze!x@'5gi5h2MP!s2$h!w0Ei2M!ys%i!tRHJ!sLH!ul~!ul1!wT+!#EK?!{T+!#qU%!xNHG!sL=i5j3HS!yi%!#oz$H!syH!#E/'1!#E/8li5k3Hs!#=R$ki5l3Hsn!s3$!sf%!#sF%i5m3P1!|,%mi5n3P1!tZ%!#q>$Li5o3HRG!s9$oi5p4HSPL!s4$pi5q3HA!~?%!#qZ$Mi5r2!tA&ri5s2!t@&si5t1X!s1$t!u9$pi5u2m!#<p$ui5v4regs!s4$vo").
Qed.

(* HREGSL, a5 = strstart (var 35) and s8 = strstart's shadow byte as pins *)
Definition MFPINS : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat); (15, EVar 35%nat); (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880))].

(** * f + 0xb7c: the match arm's FLUSH_BLOCK_ONLY arguments, to the _tr_flush_block call (ret f + 0xe28) *)
Lemma mfb_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> HREGSL regs ->
  getr regs 15 = zw (ds_strstart X) -> getr regs 24 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0xb78)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
    /\ getr R 10 = zw S /\ getr R 11 = zw (DeflSlow6_6_free.fb_bufp p X)
    /\ getr R 12 = zw (DeflSlow6_6_free.fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_slow + 0xe14)) : word)
    /\ getr R 8 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL H248 HRG P15 P24 Hstr Hbs. open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as (Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q17 & Q16 & Q5 & Q2).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  pose proof (DeflSlow6_6_free.wrap32_range' (ds_block_start X)) as Hw32r.
  assert (HwL : Z.land (ds_block_start X mod 2 ^ 64) 4294967295 = wrap32 (ds_block_start X)).
  { rewrite <- Hw32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. }
  assert (Hzx : (ds_strstart X * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = ds_strstart X).
  { rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. }
  assert (Hlen' : zw ((ds_strstart X * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 - ds_block_start X mod 2 ^ 64)
                  = zw (wrap64 (ds_strstart X - ds_block_start X))) by (rewrite Hzx; exact Hlen).
  assert (RD152 : exists bs, rdn s6a_segs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at s6a_segs m (S + 152) 8 _ _ C152 eq_refl).
  unfold cell in C96.
  unfold DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  Local Ltac mfb_fin :=
    lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact Hms|];
      repeat (split; [reg1 HR Hfr|]); fr_weak Hfr
    end.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run_gen MFPINS 30%nat [true; true]
      [RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (ELit 0); RVal (EVar 36%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)] [ds_strstart X; ds_block_start X mod 2 ^ 64].
    all: try (rewrite Hsx in *; lia).
    all: try solve [spill_rd].
    mfb_fin.
  - run_gen MFPINS 40%nat [true; false; true]
      [RVal (EAdd (EVar 32%nat) (ELit 152)); RVal (ELit 0); RVal (EVar 36%nat);
       RVal (EShr (EAdd (EVar 32%nat) (ELit 96)) 3); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 4294967295)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)] [ds_strstart X; ds_block_start X mod 2 ^ 64; W].
    all: try (rewrite Hsx in *; lia).
    all: try solve [spill_rd].
    mfb_fin.
Qed.

(** * f + 0xe28 (_tr_flush_block's return): block_start := strstart; strm = s->strm, s = strm->state (= S); to the
    inline flush_pending's _tr_flush_bits call (ret f + 0xe78) *)
Lemma mfbr_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  getr regs 2 = zw SP -> getr regs 23 = zw 2147450880 ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 9 = zw (S + 172)
  -> getr regs 24 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0xe14)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ getr R 10 = zw S /\ getr R 8 = zw S /\ getr R 21 = zw strm /\ getr R 20 = zw (S / 2 ^ 3 + 2147450880)
    /\ getr R 1 = ((waddr! (AddrA.f_deflate_slow + 0xe64)) : word)
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL P2 P23 P8 P9 P24 Hstr. open_m HDI HAF HSPL.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56.
  unfold cell in C172, C0, C56. rewrite Z.add_0_r in C0.
  run_gen [(2, EVar 33%nat); (23, ELit 2147450880); (8, EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880));
           (9, EAdd (EVar 32%nat) (ELit 172)); (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 172)) 3) (ELit 2147450880))]
    30%nat [false; false; false; false]
    [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 32%nat); RVal (ELit 0); RVal (EVar 36%nat);
     RVal (ELit 0); RVal (EVar 32%nat)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63)] [ds_strstart X; strm].
  all: try solve [spill_rd | region_sep | bcond_close].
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
Qed.

End Walk.
End FXG.
