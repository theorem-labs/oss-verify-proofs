(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                   ,             ,      donor port; as          's DSlA6a_1          l.161 / l.171): the
   11-15 image values of two Section facts as AddrA names, checked against the 11-15 AddrA (img_lo        ,
   img_hi         , shadow_of x = x / 8 + 0x7fff8000): HIS `rng RNG                  ` -> rng RNG (shadow_of
   AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) (dkf_imgsh's type); FRi `rng RNG 65536        ` ->
   rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (dkf_open's). Names only *)
(* reloc14 1b6b3d2fe80917e29d1a7e751ee57717 *)
               
(*                    (ASan deflate side, footprint form;           item 3): deflate_slow on the dsl ASan image, the
   literal arm (f + 0x598): _tr_tally_lit of window[strstart - 1] (three sym_buf bytes, sym_next += 3, the literal's
   dyn_ltree count + 1), the frame slot SP + 248 := S / 8, then bflush (sym_next == sym_end) ? the flush (f + 0x6d0)
   : the tail (f + 0xd98). State DeflSlow6_3_free.slit1. Kit: DSlA6a_1's (               ). *)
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
Ltac2 kr_t_DSlA6a_10 () := KReplay.lz_vm "#%UVC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DSlA6a_1=DSLOW_FRAME6a!t%p:!t%'!s~i:!uz&A6a4AF!tzr4SPLL!sxp6HREGSL!z\25Logic2eq00C8!zTUPropExec4getrK!|&D!}?>1Z!}8/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=mul!sC=pow!w<83and00!s^<2le!vM@1!s`>tC!#3id6ZIface7arr_ge!sxg!#4c/?ds_dyn_ltree_fc!t-s;ds_sym_nex!u2t:!t&&end!z3Y7BitsLib2BR!~Cg6Segs6a8s6a_segs!#81qFd!v_s>ds_lit_bufsize!t~rRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!w$x_!x{$!t$r<ds_hash!t'$!#;E9x00I!~#U4LibA5ExecF7mstepsF!#<5amkst!~on7s6a_romC>!|ng!#?/%03FXG4Walk8litB_pcL!wys@set!#8kr!#:m-se!#;gm6wrap16!#8WX6MemRel9!s7$_outK!#J\:4list02!#J|;4prod00K!sFA!#>s<3sub!tKB1!tK<3nat00!uy`4cel!#A{<6of_nat!}u9or!un>!ti$2!sEA!v4>div!w9=bool!um[9!#EN$Tac6reg_inK!t5A2!#?P`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!}Bf9TreeM!s0$tree_len!toc9dsl_pendA!{>`6mapped!t[b8dsl_SIZE!snb=p!uI$ing_bufC!#K]7no!#44<!#Wj&2!v2`5cell!wfc8p!#Bql!#8k-len!thb6p!#CY$!sldhea!yO[Z!}h'z!}hl6p!#D$$!t_a9zsl_inpu!#@wg<DeflBlkApi6a:zsl_outA!#Z'h!#Jp+6RZmisc!s{q3CST!uyt5rod!uts3GDo!sxq<region_facts!yfb6zp_outC!#4`;length!#UYscs_out_!#Nyu<cs_avail!#=G]!v<'5zp_in!tps8cs!}ym!y,,5dsh_K!szq9dsh_flush!#frq6dka_hiC;!s|a7!wn%A:HIGHMEM_LO!twr!|{&s_amem!t}k8amem_rng!z^V3D6S3DS68ds6!#@b^!{J'8z!#AR&!#jNfRtCellsA9rt_c!s0$!vRdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!{;24rwin!x^h!vn%E1<shbase!xb%!#G?75proj1!x/k9!t>&ok!x5j6uar_o!#F:V3Lib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#sRA7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#8/$!{Mk7A_SHGOT!svpVAR!#6FkSHB!vbg7TrApi6a6ubt_S8!#AOqUBT_!#yu<6modulo!#<yY@DeflSlow6_1_free6wf_wsz!suolbs!suk5wf_a!#KVq8apart_ij!#b>7!$#h$0C4!wE&9micromega;ZifyClasses;rew_iff_rev!#952Peano2lt!siB5mkre!#d234Znat5Nat2Z6inj_lt!$%^72eq01I!t/5:ZM!t:,!sw$!vM$!$3n=!#fk$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wA7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#h1A1!sxA=!sx0C!xo<4fi!$%NZ:FillWinMem5!}J$!|X,5Lists7ListDef3nth!#3X^!#X~%_free:zr_!#M:%!#S/r!$-c0dl!t-{d!$/ky!t-1!u6u=ds_bl_!u4z!t+/!u2u;!t+%coun!$3#s!$'D%p!#ZWsds_dept!#X[g4DS6a=ds6a!$6#+!s}k<!s}+end!#:$?2!#9bE8!sJF5!#7^H3!#8PD2!#C/;8eqb_spec!#:P;7reflect!$=n=3eq!#}?,!#5m06Forall02I!#6}W6!#z2$8sidecond!#}i[!sn'c_deno!#cKY!#{h+3mkE!#f_;3app!t/c6NoVa!#t@Z!sm,2F!#~Kc3F0'K!x'i5!snY!$FO,4e!{6$!snj3!snj1!snj:!snj9!wvj1K!$W|?5Instr;branch_!sX$2!tHj3!sn`6!#As$01!{bc=symex_read_le!#_j78eq_ind_r!#7,D3!#7wH!$1r<9mod_small!t;E7!$=M^3rd!$#YY!$Q3-ed!$'<C1!$^v:?!s<26BvBase=bytes_le_to_Z!#Szg!#Ym$Sym6sh0_rd!#=0E3!#>>?3!shF6!x/E4K!#Lj?!#SA/!ypE5Psatz!#@&7!s{;2!s{K6!s{N1!s{K5!sOK7!viE5C3!#e6$7tactics<f_equal_help!~586!~5%!#?TY!$2s$<cell!#3C$a!#E_g!$^9'9sh_apartS!#BVB1!#Af_9scs!#Agh=!t^%_of_rev!#[v73and!#7Yd7pins_okI!#<9h0!#5]dvv!uJc8vb_go!#D=e8f!soj7rg!so$I!#==f!#IJ`7flat_ok!#H]<s!}~\!tv&sok!t/@fst!#dR=9is_nonneg!#=o;>pow_po!sND:pow!sJ'!#5L49SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mo!#lm<=mod!uE$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#R+;:comparis!z5$!uW<!sL%e!#9yJ4!#9y=3Pol!$m=A!#>oF7!#lw75False00!#A|J>Riscv!sE+8store_ok!~mc>!#GN$!su'!tz3!#n+%e!w95!#ma3e!#{Q@;bv_unsigned!#nzA7!#oe%!sMB9and_morph!sOB6eq!su%!#I{6!#pu$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#qsDapp!#wJ<to_na!#=oc8!#8X%!#9IV!$bM,6acc_in!ska<rng_acc_litZ!$aYy3FRf!t%z4FRsd!u,}!#>3Y7!xY%F7accs!#32[!sl'8run_accs!#G6o5dslCA!{1c;entry!%,J$!u\a<symexF!#u:%!#?b^9sym!%/+%1!#BK`s!uT$!$3vW!sl5!#^0j<I!v;j!#Dr`3run!%3&=N00!#:5@5bv_eq!#FE`reg!|m]!we+_reg!#ITdchang!$`qZ!sn-sr_pi!$c>Z!uJ&5sr_i!#I7ainv!vyc4s_pc!sh`9mem!#SS^!v-+_log!#`lU7CatExec6wbytes!#_`RZ_to_le_!sc%!~]c6szwrap!$5LqDI_st_fcK!#{Drtree_id01!$lHo4toff!sxp5tsiz!#:[V!$:878sxaddm16!$$8sset!$&Bz7!s~'!#B#x:!yz%topS!}:^D!$`R$_!|c1!$P`p9AF_w!}d^!#cL%;sub_frang!sobA!so-_later!su`@!su/here!x_z>!ve+!xc$!$@99x01!#4zp7DI_eqst!vBa!s7$_out!xxg>!st,refl!sr`:in!ykh@cell_write_other!xtzC!t6-same_eqS!#AUb:!%%]$_sub".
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
      (*          's first branch (its DSlA6a_4         , speed, proof only): a store level whose DI fact is already in
         the context is not walked again, so the walk can be given one store per sentence (wb_down); in one call it
         never fires *)
      first [ lazymatch goal with _ : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ M _ |- _ => idtac end
            |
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
      end ]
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
      (*          's first branch (its DSlA6a_4         , speed, proof only): a store level whose AF fact is already in
         the context is not walked again, so the walk can be given one store per sentence (wb_down); in one call it
         never fires *)
      first [ lazymatch goal with _ : AF6a _ _ _ _ _ _ _ M |- _ => idtac end
            |
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DSLOW_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end ]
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


(* IREGSL as pins: S = var 32, SP = var 33 *)
Definition LPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat);
   (19, EShr (EAdd (EVar 32%nat) (ELit 128)) 3); (22, EShr (EAdd (EVar 32%nat) (ELit 144)) 3);
   (6, EShr (EAdd (EVar 32%nat) (ELit 172)) 3); (25, EShr (EAdd (EVar 32%nat) (ELit 140)) 3);
   (27, EShr (EAdd (EVar 32%nat) (ELit 120)) 3); (20, EShr (EAdd (EVar 32%nat) (ELit 112)) 3);
   (21, EShr (EAdd (EVar 32%nat) (ELit 88)) 3); (7, EShr (EAdd (EVar 32%nat) (ELit 160)) 3)].

(* vars: 35 strstart - 1, 36 c = window[strstart - 1], 37 W, 38 PB, 39 lit_bufsize, 40 sym_next. Fresh addresses
   only: the sym_next reloads are served by the stores, the sym_buf reloads by the first read *)
Definition LITARDL : list (option expr) :=
  [RVal (EShr (EAdd (EVar 32%nat) (ELit 96)) 3); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat);
   RVal (EAdd (EVar 32%nat) (ELit 5904)); RVal (EAdd (EVar 35%nat) (ELit 1)); RVal (ELit 0); RVal (ELit 0);
   RVal (EVar 36%nat); RVal (ELit 0); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 40%nat);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].

(** * f + 0x598 -> f + 0x688: the tally's three sym_buf bytes (the count's address is a base of its own, S + 4 c,
    whose span would meet the state's in one run: the count update is the next block) *)
Lemma litA_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> IREGSL regs ->
  1 <= ds_strstart X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * ds_lit_bufsize X ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x598)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_slow + 0x688)) : word) M s6a_rom)
    /\ DI m1 M (slitA X) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ HREGSL R /\ getr R 6 = zw ((S + 172) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw ((S + 96) / 2 ^ 3 + 2147450880)
    /\ getr R 12 = zw (arr_get (ds_window X) (ds_strstart X - 1)) /\ getr R 15 = zw (S + 5904)
    /\ getr R 10 = zw (arr_get (ds_window X) (ds_strstart X - 1) * 2 ^ 2)
    /\ (forall r : reg, reg_in r [6; 10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL H248 HRG Hs1 Hsn0 Hsn3 Hwb.
  open_m HDI HAF HSPL. unfold cell in H248.
  pose proof HRG as ((Q29 & Q30 & Q31 & Q1 & Q8 & Q9 & Q18 & Q23 & Q26 & Q17 & Q16 & Q5 & Q2)
                     & Q19 & Q22 & Q6 & Q25 & Q27 & Q20 & Q21 & Q7).
  pose proof HDI as (_ & (Cw & _) & _). pose proof HC as (Lw & _). rewrite Lw in Cw.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (AM0 & AM1 & AM2 & AM3 & AM4 & AM5 & AM6 & AM7).
  pose proof (amem_bndS _ _ AM2) as B2. pose proof HAF as (_ & _ & SSW & _).
  pose proof (ds6a_strstart _ _ _ _ Hsc) as C172. pose proof (ds6a_window _ _ _ _ Hsc) as C96.
  pose proof (ds6a_sym_buf _ _ _ _ Hsc) as C5888. pose proof (ds6a_sym_next _ _ _ _ Hsc) as C5900.
  unfold cell in C172, C96, C5888, C5900.
  (* the reads' values in the cells facts' own form (arr_get) *)
  pose proof (Hwb (ds_strstart X - 1) ltac:(lia)) as Hw1.
  assert (Ecc : wrap8 (arr_get (ds_window X) (ds_strstart X - 1)) = arr_get (ds_window X) (ds_strstart X - 1))
    by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  run_gen LPINSL 70%nat [true; false; false; true; false; false; false; false] LITARDL
    [(35%nat, 65536); (36%nat, 256); (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 18)]
    [ds_strstart X - 1; arr_get (ds_window X) (ds_strstart X - 1); W; PB; ds_lit_bufsize X; ds_sym_next X].
  all: try solve [spill_rd | region_sep | bcond_close].
  apartF 0%nat 5%nat A05.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(5%nat) M in di_fwd HDI Mj [KSymNext] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(4%nat) M in di_fwd HDI Mj [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(3%nat) M in di_fwd HDI Mj [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0; KSymNext] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(2%nat) M in di_fwd HDI Mj [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0; KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) 0] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(1%nat) M in di_fwd HDI Mj [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0; KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) 0; KSymNext] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M [KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X) 0; KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 1) 0; KSymNext; KPb (ds_lit_bufsize X + ds_sym_next X + 2) (arr_get (ds_window X) (ds_strstart X - 1))] end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(5%nat) M in af_fwd_rec HAF Mj end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(4%nat) M in af_fwd_rec HAF Mj end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(3%nat) M in af_fwd_rec HAF Mj end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(2%nat) M in af_fwd_rec HAF Mj end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    let Mj := wb_down constr:(1%nat) M in af_fwd_rec HAF Mj end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    af_fwd_rec HAF M end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    exists R, M end.
  lazymatch goal with Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    split; [exact Hms|] end.
  split; [eq_DI; unfold slitA; st_close ltac:(first [rewrite Ecc | rewrite Z.mod_small by lia]) |].
  split; [the_AF|].
  split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc |].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [unfold DSlA6a_1.HREGSL; repeat split; reg1 HR Hfr|] end.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    repeat (split; [reg1 HR Hfr|]) end.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    fr_weak Hfr end.
Qed.

Definition litB_pcL (Y : deflate_state) : word :=
  if ds_sym_next Y =? ds_sym_end Y then ((waddr! (AddrA.f_deflate_slow + 0x6d0)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0xd88)) : word).

(* litB's entry registers as pins: HREGSL, a2 = c (var 35), a5 = S + 5904 *)
Definition LBPINSL : list (Z * expr) :=
  [(29, EVar 32%nat); (30, EAdd (EVar 32%nat) (ELit 96)); (31, EAdd (EVar 32%nat) (ELit 5900));
   (1, EAdd (EVar 32%nat) (ELit 5888)); (8, EAdd (EVar 32%nat) (ELit 168)); (9, EAdd (EVar 32%nat) (ELit 172));
   (18, EAdd (EVar 32%nat) (ELit 180)); (23, ELit 2147450880); (26, EAdd (EVar 32%nat) (ELit 184));
   (17, EAdd (EVar 32%nat) (ELit 160)); (16, EAdd (EVar 32%nat) (ELit 176)); (5, EAdd (EVar 32%nat) (ELit 164));
   (2, EVar 33%nat); (12, EVar 35%nat); (15, EAdd (EVar 32%nat) (ELit 5904)); (10, EShl (EVar 35%nat) 2)].

(* the literal's count read: a stride-4 tree entry, by its cell fact (the hook reads strides 1 and 2 only) *)
Local Ltac fq_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(** * f + 0x688: dyn_ltree[c].Freq++, the frame slot SP + 248 := S / 8, bflush (sym_next == sym_end) ? the flush
    (f + 0x6d0) : the tail (f + 0xd98) *)
Lemma litB_blkL : forall regs m1 m Y c,
  DI m1 m Y -> AF m -> SPLL m -> HREGSL regs ->
  getr regs 12 = zw c -> getr regs 15 = zw (S + 5904) -> getr regs 10 = zw (c * 2 ^ 2) ->
  0 <= c < 256 -> 0 <= arr_get (ds_dyn_ltree_fc Y) c < 65536 ->
  0 <= ds_sym_next Y < 2 ^ 18 -> 0 <= ds_sym_end Y < 2 ^ 18 ->
  exists R M1 M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x688)) : word) m s6a_rom)
           (mkst R (litB_pcL Y) M s6a_rom)
    /\ DI M1 M (set_dyn_ltree_fc Y (arr_set (ds_dyn_ltree_fc Y) c (wrap16 (arr_get (ds_dyn_ltree_fc Y) c + 1))))
    /\ AF M /\ agree_out [(sp - 368, 368)] m1 M1
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp ->
          a + Z.of_nat w <= SP + 248 \/ SP + 256 <= a -> cell s6a_segs M a w v)
    /\ cell s6a_segs M (SP + 248) 8 (S / 2 ^ 3)
    /\ (forall r : reg, reg_in r [10; 12; 13; 15]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_10 ()) [] "#<Cyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005NS1Dg005lS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007=S1Fg008XS1Gf3f2f1O<g00:0S1H!s]:Q1FQ1Gf3O8g00;DS1I!sO%5flush!sI$f4O4g00<VS1J!sC%2spf7O3g00=jS1K!uX%>DS1Lf8g00?ES1MQ!vb$?hS1N!vS'1!vV+OO1S1PO1S1Qg00@FS1Rg00@bS1SQ15Q1QO2dO3O2g00AES1Tf4O1O3Q!t9$Q1Lf9Q!t/$Q1N!s|$1!t&/UO1S1VO1S1WQ1RQ!sx&W!sx&Q1Tg00BIS1Xp,1SQ!tl,!tr+!s2/1Q!x~%YO1S1ZO1S1[!t4%\!s,%]O1!s$%S1^O2S1_O1S1`!ty/:!ty-2!st&aO1S1b!tl-b!tl1fS1cf6g00CCS1d!sa'!uV&eQ1eO2S1fO2O1!wK$C`S1gg00D;S1hg00DWS1if7!v]$E5S1jf7!u^-!z^$kO1S1lO1S1mO2O2Q1gQ1hQ1ig00EQS1nQ!z:$FcS1of9O1f8O3S1pO2Q1jQ1p!vT4!s%/!s|$q!v6,r!s,%sO1S1tO1S1u!t@3HCS1vf:O1!t-&!s2$Q1dQ1e!t8'1Q!|z%wO1S1xO1S1yO2S1z!sq3I_S1{f;!sq+!s2$Q!sN%f:Q!|XH!{y&>f=f<O<Q!vy$K:S1|g00L;S1}!uu71!s+1!s//!s%%!{T$~!v5'!v2$20!s,%!s:-!s@'2!t2:1Q!sT73!t`=!s/$!t7%!s^54g00MOS25!v$=O6S26!vM1Q1cg00N`S27!sQ$O1!tM$7O1S28O2S29f>f=O;!vX%P?S2:!w<M?f>g00QPS2;f=O1g00RjS2<!s2&TBS2=!s2&UZS2>f=O1O?!xp$K!zr%W2S2?f=O1Q2?!tm&O3!sG/XLS2@!sG%@!sG-KQ1DQ27!s?%!uO'O3O2O2!|W$YiS2AQ1>Q1>Q2AQ1BQ1B!s/,!ua$ZCS2BQ1}p,3RNGg00[KS2Cp,2fxfD!~e$<Q!#5d/!yK8!x+22Q1aO1S2DO1S2EO1S2FO1S2G!x6/H!xI5IQ1RO3S2JfBg00\LS2KO5Q!t\'2g00]_S2LfAO1f0Q2KO5O4!vD$!|0N1f0g00_?S2MfAg00``S2NQ1DQ1o!s~$@g00b2S2OQ1XQ1n!s@/O!zq%3O1O2O1O4O2!|x$Q!#:FB0O8S2P!w5%cCS2Qg00dJS2Rg00djS2S!t3$DO2S2Tg00eJS2U!s9%g00ejS2V!st&!wM%\O1S2WO1S2XO2S2YQ2XO4g00fGS2ZQ2TO1S2[O3S2\fCf!y^'Dg00fgS2]!s1%gFS2^Q1}fEf2f1f0O5Q1hQ2Yf3O2S2_Q1hQ1Xf4g00hHS2`f!uj$!tT$O2S2ag00hhS2b!sN&5Q2`f4!#4n$XQ2Y!~811Q1VO1S2c!xW,dO2S2eO2!sf%!sX$mO2S2ff5O2O2S2gQ!tm%7f6f5f4O5!#?W$!s+/S2h!s/%i201vpB1120i211w!s1$1i221a!s1$2Q1!su'0Q2eg00iBS2iQ!s%7g00iaS2j!tu%kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qg00j@S2r!#=&$!#8H'!#=l'2sO2S2tO2S2uO5S2vQ16Q15O1S2wQ1Kg00j]S2xg00k=S2yf0Q2RQ2w!#<j&b!{t&z!s=1Q!s=&{!s=1!tG%OO1S2|O1!sJ&}!sJ1W!s=&~Q2ZQ2wO1S30O3!s$%S31O2g00lDS32O3S3!#>M,4f1O2S34Q1LfFf1O2O3!wA'31r!w'$!#3z%!s$%i241MpB0124O2i252M1!s4$5O2i261R!s3$6O2f0Q1|Q1}Q22Q23Q24Q!#7]329f@f?O;!x2$!#79MBfAQ2;f@O1Q2<!s,%=!s,%>f@!#6}/Q2?!s?%!#6x5Q2@!sB%!#6s6@!#6s6!tvSCfBQ2;fA!tv%!s,$=!s,%>fA!tv4A!tv>A!tv;A!tv5Q!#8d?Q!#8_,!#6|'HQ2JfFQ!#780Q2LfE!#73`Q2MfEQ!#7%'EO1fDQ!#6|1!s;$!#6|:2P!s+$QQ2\fG!#5F+Q2]!s+$!~V$I!#5<'!#3;&!#36$!#31$!#3+,vQ2wQ!{a+!{X%J!{d%5!{['!{V5!{Q'!{K'!{F-!xzOEfDQ2;fC!xz%!s,$=!s,%>fC!xz4D!xz>D!xz;D!xz6!s{/E!s{>E!s{;E!s{3!yuVLQ2JfJ!yu6I!yueI!yu,IO1fH!yu3!s;$!yuGK!yu:M!yu_N!#6O-!yrP!w|+G!w|>H!w|;H!w|4!s]/I!s];I!s]1!xYVPQ2JfN!xY6M!xYeM!xY,MO1fL!xY3!s;$!xYGO!xY:Q!xY_R!xYc@fK!w^;L!w^1g00ldS36!#<LCNfMf=!#P@&miS37!sY/fN!sR'fMO8!sK%o4S38Q1}!sB%fM!ws$g010>S39fMO1!s5%1US3:!sM'p!sM&!v|$!tT&fN!w$$g012^S3;!su%g013bS3<!wC%3;fNg014jS3=p,1pO1Q29O3Q1=g0167S3>!uw$A!sw&0O1g016PS3?Q1@O1S3@O3O1S3AQ!sP'fPf1O1Q!s?%!#@S&71x!wT$7!wT/!{w%!v,2O!v,+N!v,$Q!v$%!s=$fN!uY%39fN!u{$Q!uv%O!sV&!uv4O!u[+!sf$Q!ul-OQ!ug3Q!u;/Q!u;4!u65!}PVUQ2JfS!}P6R!}PeR!}P,RO1fQ!}P3!s;$!}PGT!}P:V!}P_W!}P\!y72Q!y7+P!y7/R!y7$Q!y7+Q!y7/R!sV$Q!y75R!x~+R!y73R!y7AT!y7G!tl+S!tl$R!tl+R!tl/!uD%R!tl5S!t[+S!tl3S!tlAU!tlD!z{VYQ2JfW!z{6V!z{eV!z{,VO1fU!z{3!s;$!z{GX!z{:Z!z{_[!z{]!xm$U!xm$T!xm+U!xm/V!xm$U!xm5V!x\+V!xm3V!xmAX!xmE!tW%V!tW/W!tW$V!tW5W!tF+W!tW3W!tWAY!tWB!zDV]Q2Jf[!zD6Z!zDeZ!zD,ZO1fY!zD3!s;$!zDG\!zD:^!zD__!zD]9fX!xX/Z!xX$Y!xX5Z!xG+Z!xX3Z!xXA\!xXC!tK+[!tK$Z!tK5[!t:+[!tK3[!tKA]!tK@!y{VaQ2Jf_!y{6^!y{e^!y{,^O1f]!y{3!s;$!y{G`!y{:b!y{_c!y{]!xL$]!xL$\!xL5^!x;+^!xL3^!xLA`!xLA!t62_!s}+_!t63_!t6Aa!t6>!yZVeQ2Jfc!yZ6b!yZeb!yZ,bO1fa!yZ3!s;$!yZGd!yZ:f!yZ_g!yZ\!x7/a!w~+b!x73b!x7Ad!x7?!sh%c!sy3c!syAe!sy<!y0ViQ2Jfg!y06f!y0ef!y0,fO1fe!y03!s;$!y0Gh!y0:j!y0_k!#3d\;fe!wz3f!wzAh!wz=!sf%g!sfAi!sf:!x`VmQ2Jfk!x`6j!x`ej!x`,jO1fi!x`3!s;$!x`Gl!x`:n!x`_o!x`_i!wgAl!wg:fV!#g<OlfkQ2;fjO1Q2<!s,%=!s,%>fj!#g<%g0172S3BQ1}flg0185S3C!ti&!vw&Q2iQ2jO1g019=S3D!v_$;fk!#w\$n!s5/O7!z@$!st+:OS3E!st'eQ2kQ!se&<!se1<!se9;US3F!se7=!se1=!se-g01<[S3G!sj'=fS3H!sj%!vD&1SQ2>!sX$6!sV%>lS3I!sV$!sH$!sD'4!sD%@5S3J!sA23!sA%AQS3K!wVMmfl!sg'<g01BfS3L!sK$!v^&!u~&!uF&!sQ'5!ym/!}YVrQ2Jfp!}Y6o!}Yeo!}Y,oO1fn!}Y3!s;$!}YGq!}Y:s!}Y_t!}Y]!zA$nQ!{q;!zF';fm!{l1m!{,3oQ!{g;n!{g1n!s`6!{b:!s`0=!s`0G!s`&!{X7n!{X&Q!{S%o!{8+n!{S&Q3J!s<2!#:/$!{INpfo!sb'<Q!{D-n!{D%!s,$!u$$!sL'!{D1!us+p!vU<o!vU1o!vU3p!vU<!s`0=!s`0G!s`&!vU7o!vU1p!v?+o!vU-!s<1!vUTqf!sb+!vU0o!vU%!s,$!u$$!sL'5!~q`vQ2Jft!~q6s!~qes!~q,sO1fr!~q3!s;$!~qGu!~q:w!~q_x!~qbr!zV<q!zV1q!zV3s!zV<r!zV1r!zV3s!zV9r!zV1s!z@+r!zV-!s<1!zVTtfs!sb'!zV0r!zV%!s,$!u$$!sL'5!~'7t!uq<s!uq1s!uq3t!uq9s!uq1t!u[+s!uq-!s<1!uqTuft!sb'!uq0s!uq%!s,$!u$$!sL'5!}G^zQ2Jfx!}G6w!}Gew!}G,wO1fv!}G3!s;$!}GGy!}G:{!}G_|!}Gbv!yr<u!yr1u!yr3w!yr9v!yr1w!y\+v!yr-!s<1!yrTxfw!sb'!yr0v!yr%!s,$=!s,%!sL%5!|c0!u5$x!u59w!u51x!tw+w!u5-!s<1!u5Tyfx!sb'!u50w!u5%!s,$=!s,%!sL%5!|#\~Q2Jf|!|#6{!|#e{!|#,{O1fz!|#3!s;$!|#G}!|#9p+01@!|&^p+01A!|,]!y<$z!y<9y!y<1{!x~+z!y<-!s<1!y<T|f{!sb'!y<0z!y<%!s,$=!s,%!sL%5!{I-!te$|!tO+{!te-!s<1!teT}f|!sb'!te0{!te%!s,$=!s,%!sL%5!zyYp+01CQ2J!x4$!{#5!y3$!{&d!sl$!{,+!sz'~!{02!s>+!{3Fp+01B!{6=D!{6bE!{6]!y%$~!xk+}!y%,!uV$!s?+~!y+V!wk$!vk&!sh%!y20~!y2%!s,$=!s,%!sL%5!zo+!xV%!tS'!w8&!tVXB!yH&!sk+!tY/!s:&Q2<!s0+=!s0+!sX+5!zo[G!zo&E!zo9D!zohD!zo0DO1p!|9%!zr4!sA'!zuJF!zu=H!zubI!zu]!vn$C!y//B!y/ZE!v[&!sk$C!y/6C!y/+C!y/+C!y/+C!y/&!tGUF!tL$!sm&D!tG6D!tG+D!tG+D!tG+DO1O5!zNYK!zN&I!zN9H!zNhH!zN0H!z3%G!zN6!sA'!zNJJ!zN=L!zNbM!zN]!xiQH!v&&!x7$F!xi$1gg01D8S3!v[%O1Q1g!sz&!s6+Q2Qg01EOS3N!t1@!t#&GO1O8!xV$!si%!|+%;!wc&!$bb&FO2S3OQ1FO!#jO2!w4'!#|;=!zo1H!zo+H!zo+H!zo+H!zo]O!zo&M!zo9L!zohL!zo0L!zT%K!zo6!sA'!zoJN!zo=P!zobQ!zoY!sV%f0Q!z'%J!z'2K!z''Q!y~IJ!y~'L!v5+!y~'KQ!yq=M!$'-B!t`,L!t`RK!t`'!sd&!t`-L!t`>N!#~G>!{Q1L!{Q+L!{Q+L!{Q+L!{Q]S!{Q&Q!{Q9P!{QhP!{Q0P!{6%O!{Q6!sA'!{QJR!{Q=T!{QbU!{Qa!yb,N!ybRN!yb'P!v$+!yb'O!yb>Q!$,'A!tNLO!tN'Q!wW%!tN-P!tN>R!$$\<!{01P!{0+P!{0+P!{0+P!{0]W!{0&U!{09T!{0hT!{00T!zm%S!{06!sA'!{0JV!{0=X!{0bY!#7[a!yPLQ!yP'Sp+01R!yP/S!yP>U!$/-A!w=%!sf=V!$/-:!z61T!z6+T!z6+T!z6+T!z6][!z6&Y!z69X!z6hX!z60X!ys%W!z66!sA'!z6JZ!z6=\!z6b]!#>kb!w}$V!xh>Y!xhIW!xh+W!xh+W!xh+WO1O5g01Fa!w^C!%=t'ra!#H--,2HH!vz%1!%6Q$F!sD$O2Q1!%>I$!$}q/2cO1S3PO1S3QO2S3RO2S3SO2S3T!si-ip,1!s;$U!%$p$p,!%<d;1Q!%<L%3V!%/3/3WO2S3XQ!t0%YO2S3Z!t0'jQ1i!$%L'O!%%|&!$%]+cQ1e!$m#,2S3[O2!sp$O2S3\!tw/!#vH'!sm,!#vY&!s[0]!s[1F!s[3F!tJ1@!tJ-^!sm-_!sm1=!sm3!$6N,!s[,`!s[1H!s[3!s7&!w#4UO1S3aO1S3bO1S3!x$$dO1S3e!t'-f!t'/g01H<S3g!yM$!t1/!s8'Q1XQ2`g01IBS3hQ1Dg01IbQ2>!uf'!uh$iO1S3jg01K=!sA/S3kO2S3lO2S3m!tO+n!tL/LZS3o!tL-j!tL$!s8'!#pe$g01M_!tA3pO2S3q!s{+rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3y!#7G%TQ3y!#68X`!#68%^!#688]!#68g]!#68/]!#5u$\!#685!sA'!#68I_!#68<a!#68ab!#Un\!wS$1gQ3ZQ3x!w\Yd!w\&b!w\9a!w\ha!w\0a!wA%`!w\6!sA'!w\Jc!w\=e!w\bf!w\]!wS$1gQ3\Q3w!w\Yh!w\&f!w\9e!w\he!w\0e!wA%d!w\6!sA'!w\Jg!w\=i!w\bj!w\]!wS$1gQ3]Q3v!w\Yl!w\&j!w\9i!w\hi!w\0i!wA%h!w\6!sA'!w\Jk!w\=m!w\bn!w\]!wS$1gQ3_Q3u!w\X20!w\&n!w\9m!w\hm!w\0m!wA%l!w\6!sA'!w\Jo!w\<21!w\a22!w\]!wS$1gQ3`Q3t!w\Y4!w\%22!w\821!w\g21!w\/21!wA$20!w\5!sA+!w\I23!w\=5!w\b6!w\]!wS$1gQ3fQ3s!w\Y8!w\&6!w\95!w\h5!w\05!wA%4!w\6!sA'!w\J7!w\=9!w\b:!w\]!wS$1gQ3nQ3r!w\Y<!w\&:!w\99!w\h9!w\09!wA%8!w\6!sA'!w\J;!w\==!w\b>!w\]nQ3rg01O8p!#U=chQ1iQ1G!#OD%GQ1FO2O2g01PL!t'i!sN'O2S3zQ1h!s6'!wE$4O1S3{O2S3|!tC$Qd!tC]A!tC'g01S:S3}Q3O!#W_91ZO1S3~O1S40O2S41O2S4!um%TM!tPU!%f#9!s%&wO1S43O1S44O!%`4245!u3,S4!$`K%UiS47!#y['45O2S48!s-&9Q1gQ47p!%=t$W:S4:O2S4;!s=%!#XE+3[O2S4<!s='!#Wm-S4=!s='!#WO&3^O2S4>!s='!#Vw-S4?!s='!#VY%g01X>S4@O2S4A!s?$!#Ug'3lO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4I!sz$9Q4H!#3ZXD!#3Z%B!#3Z8!%cZX!wS$!#3Z,A!#3Z/A!#3?$@!#3Z5!sA'!#3Z:!%cZ<!tA%0O8S4J!#3~/C!#3~<E!#3~aF!#3~[!ww%1gQ4;Q4G!x$YH!x$&F!x$9E!x$hE!x$0E!we%D!x$6!sA'!x$;!w\2G!w\=I!w\bJ!w\]!wS$1gQ4<Q4F!w\YL!w\&J!w\9I!w\hI!w\0I!wA%H!w\6!sA'!w\JK!w\=M!w\b!%VN\!wS%1gQ4=Q4E!w\YP!w\&N!w\9M!w\hM!w\0M!wA%L!w\6!sA'!w\JO!w\=Q!w\b!%UQ\!wS%1gQ4>Q4D!w\YT!w\&R!w\9Q!w\hQ!w\0Q!wA%P!w\6!sA'!w\JS!w\=U!w\bV!w\]!wS$1gQ4?Q4C!w\YX!w\&V!w\9U!w\hU!w\0U!wA%T!w\6!sA'!w\JW!w\=Y!w\bZ!w\]!wS$1gQ4AQ4B!w\Y\!w\&Z!w\9Y!w\hY!w\0Y!wA%X!w\6!sA'!w\J[!w\=]!w\b^!w\]AQ4Bp!{O$!#E,A!w>$!%bF%1YFS4K!uK$O!%b1%Z]S4L!uE&!%HS$4:!wL%!s=,!#Jn/!sB4E!sB>!#Jx,!sB4!#J},!sB4!#z]&4@!y$&D!s%$h!#K'+f1O2S4M!#z'$f2!s5%NQ3mO2S4O!#~N$f2O2S4Pg01[jS4Q!t,&`f4f3O4!w;%S4R!wD+000i284len'!wR$8i292P!s2%9!vL%]6S4S!tu+!$I7'GO2S4TQ2V!w9%O2S4!%U4$g01^FS4V!w9,!uA-o!uA0WQ1hQ4NQ3qO2S4XQ!tg1!t_%!tY/_bS4Y!we5!zh$!s?+!%6J0!s?-!#Nj-3!$%t&pO2S4Z!sK&\!#|R-p!zc'!z]/!s$1!~xYa!~x&_!~x9^!~xh^!~x0^!~]%]!~x6!sA'!~xJ`!~x=b!~xb!%NS\!~>%]!z'%!|b+^!~99^!~9>^!~9>^!~9>^!~9>^!~9;4MQ4OQ4PQ!}]+c!}]1[!{t>Q!}J+^Q4TQ!}2&Q!},%^!},/4WQ4XQ!ssBY!v853!s?0!|d9^!|d3!|Y+_!|YS!vQ/_!x$9_!x$>_!x$>_!x$>_!x$>_!x$Md!x$1\!x$H_!x$5_!x$6\!x$E_!x$;_!x$;_!x$<`!x$P!#5YXe!#5Y%c!#5Y8b!#5Ygb!#5Y/b!#5>$a!#5Y5!sA'!#5YId!#5Y<f!#5Ya!%VR\!zs+a!|J9b!|J>b!|J>b!|J>b!|J>b!|JMg!|J1]!|JHb!|J5b!|J6]!|JEb!|J;b!|J;b!|J<c!|JQ!vO/c!wg>c!wg>c!wg>c!wg>c!wgMh!wg1^!wgHc!wg5c!wg6^!wgEc!wg;c!wg;c!wg<d!wgN!#51Xi!#51%g!#518f!#51gf!#51/f!#4n$e!#515!sA'!#51Ih!#51<j!#51ak!#51de!|1>f!|1>f!|1>f!|1>f!|1Mk!|11_!|1Hf!|15f!|16_!|1Ef!|1;f!|1;f!|1<g!|1O!vM/g!wI>g!wI>g!wI>g!wIMl!wI1`!wIHg!wI5g!wI6`!wIEg!wI;g!wI;g!wI<h!wIL!#4RXm!#4R%k!#4R8j!#4Rgj!#4R/j!#47$i!#4R5!sA'!#4RIl!#4R<n!#4Rao!#4Rdi!{k>j!{k>j!{k>j!{kMo!{k1a!{kHj!{k5j!{k6a!{kEj!{k;j!{k;j!{k<k!{kM!vK/k!w'>k!w'>k!w'L30!w'1b!w'Hk!w'5k!w'6b!w'Ek!w';k!w';k!w'<l!w'J!#3nW31!#3n%o!#3n8n!#3ngn!#3n/n!#3S$m!#3n5!sA'!#3nH30!#3n;32!#3n`33!#3ndm!{M>n!{M>n!{MM3!{M1c!{MHn!{M5n!{M6c!{MEn!{M;n!{M;n!{M<o!{MK!vI/o!ve>o!veM4!ve1d!veHo!ve5o!ve6d!veEo!ve;o!ve;o!ve;30!veH!#32X5!#32$33!#32732!#32f32!#32-32!~o$31!#324!sA+!#32I4!#32<6!#32a7!#32c31!{/=32!{/M7!{/1e!{/G32!{/432!{/6e!{/D32!{/:32!{/:32!{/<3!{/I!vG/3!vGM8!vG1f!vGH3!vG53!vG6f!vGE3!vG;3!vG;3!vG<4!vGF!~NY9!~N&7!~N96!~Nh6!~N06!~3%5!~N6!sA'!~NJ8!~N=:!~Nb;!~Ne5!ziM;!zi1g!ziH6!zi56!zi6g!ziE6!zi;6!zi;6!zi<7!ziFg01a6!#4}&g01bPg01bk!s8'!~Q$g01d=!s83eK!s\-fPQ2Rg01gfS4hg01hjg01inQ1<g01jTO2O1Q2ZQ4hO1O3!vD$g01ka!sw%1g01m:!s2&!td%fIO3!uZ%!y\+7g01nRS4iQ2qg01obS4jO5!sF-Q4j!sA$212S4k!%Tz&!sF+8Q!sa$Q!s\18!s\%Q4kO!%4TX3>!}l&<!}l9;!}lh;!}l0;!}Q%:!}l6!sA'!}lJ=!}l=?!}lb@!}l\!#3?+!wy8;!wy-!xg%!'JD5!wX$!w8%!s_+=Q!'4r42|O1S4l!$Y6$mO1O2S4nQ2q!$\W'5!si22fQ2q!%3?-kO1S4oO2S4p!sS4!'6252!'62$4qO1S4rO1S4!%,@&4t!t$2!sW+x!tm%u!s,%vO2S4w!t:G1Q3aO1S4x!$[k'2S4y!t48!$\L$8O1S4zO1S4{!sW,|!t9I!vh%}!t9/~!t914sO1S50O2S51!sz@!wO$1O2S52!sh-3eO2S53!s`@3d!s`'4!vk;YO1S55!vi$56O1S57O2S58!s}=2FO1S59O2S5:!s{;2Q1P!sy%;O1S5<!s2%=O2S5>!u#>8O1S5?O2S5@!t$;!'Hr'S5AO2S5B!su=3c!uq%C!sr;!'CL&!$ar+S5D!wu+5E!t%=5<O1S5FO2S5G!t+$N!$bu0!s%43P!xw+!s$-S5HO1S5I!t7:!xP%J!t/$_!t[;iO2S5K!tS'UO1S5L!sR:!vP%M!v,%Q2r!{]7!xy%!tk%NO2S5OQ2tO2S5P!xP4!s%C5H!uj7!t,,Q!s,%RO2S5S!u%;!|,$T!}Z:4lO1S5U!sw'VO2S5W!yv>!zK$XO2S5Y!y&:43!tn,ZO2S5[!{o>E!y>%\!xpH!s%5!v>A!tT']!v8;!|\$^Q2qp,1!v];4vO2S5_!uc-!zs%`!#4rE4z!tU+2S5a!#5}<2W!t~/bO2S5c!t^;oO2S5d!#3=<!sr1!{f$f!tz@2F!sQ%gO2S5h!~H>aO1S5iO1S5j!t,'kO2S5l!v~;!xm$mQ2qQ5O!tQ>\O1S5nO2S5o!w,/!t^$!#;H@56!tU%qO2S5r!sc/!s8$s!tg;!u,$!#;c81Q2D!s{%!#;c$5!xn$!#;c=5;!xM%x!tM/9O2S5y!tM;7O2S5z!tM:5i!x+,{O2S5|!#@9-!tG-4u!tG%}!tG/!ve$~!&Hs0!s$M!#F-X!&&S%3!&&S83@!#F-g!&&S/3@!#Ek$?!#F-5!sA'!#F-I!&&Y<3!&&Ya3E!#F-d?Q!#Dj>@!#Dj%!#DV3@Q!#D%$!#C[3@Q!#C4$!#Ba3@Q!#B:$!#A~3@Q!#Ai$!#A]3@Q!#AH$!#@w3@Q!#@d$!#@63@Q!#?{$!#?X3@Q!#?H$!#>n3@Q!#>[$!#=v3@Q!#=k9@Q!#=`$!#=X3@Q!#=M$!#;n3@Q!#;c$!#;=3@Q!#;&$!#:_3@Q!#:O$!#9O3@Q!#9D:@Q!#99$!#9,3@Q!#8f$!#8>3@Q!#83$!#7c3@Q!#7K$!#6u3@Q!#6j9@Q!#6W$!#6K3@Q!#63$!#6#3@Q!#5t$!#5N3@Q!#5>$!#523@Q!#5#$!#4\0@Q!#4L$!#4@]!t3/A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V<A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V;A!{V8A!{Vb!#<nX!&8R%3!&8R83D!#<ng!&8R/3!&87$3!&8R5!sA+!#<nI!&8R<3!&8Ra3I!#<ndC!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x;D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x:D!#3x7D!#3xb!t1/E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;<E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;;E!{;8E!{;`!#<3X!&F7%3!&F783H!#<3g!&F7/3!&Et$3!&F75!sA+!#<3I!&F7<3!&F7a3M!#<3dG!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3];H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]:H!#3]7H!#3]`!t//I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx<I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx;I!zx8I!zx^!#;UX!&Ru%3!&Ru83L!#;Ug!&Ru/3!&RZ$3!&Ru5!sA+!#;UI!&Ru<3!&Rua3Q!#;UdK!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B;L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B:L!#3B7L!#3B^!t,/M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z]<M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z];M!z]8M!z]\!#:wX!&^C%3!&^C83P!#:wg!&^C/3!&^$$3!&^C5!sA+!#:wI!&^C<3!&^Ca3U!#:wdO!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#;P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#:P!#3#7P!#3#\!t'/Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB<Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB;Q!zB8Q!zBZ!#:AX!&iT%3!&iT83T!#:Ag!&iT/3!&i9$3!&iT5!sA+!#:AI!&iT<3!&iTa3Y!#:AdS!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d<T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d;T!~d8T!~d[!t%/U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#<U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#;U!z#8U!z#X!#9cX!&u%%3!&u%83X!#9cg!&u%/3!&tf$3!&u%5!sA+!#9cI!&u%<3!&u%a3]!#9cdW!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I<X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I;X!~I8X!~IY!t#/Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd<Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd;Y!yd8Y!ydV!#9,X_!#9,%]!#9,8\!#9,g\!#9,/\!#8j$[!#9,5!sA'!#9,I^!#9,<`!#9,aa!#9,d[!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-<\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-;\!~-8\!~-W!s}/]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI<]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI;]!yI8]!yIT!#8OXc!#8O%a!#8O8`!#8Og`!#8O/`!#84$_!#8O5!sA'!#8OIb!#8O<d!#8Oae!#8Od_!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k<`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k;`!}k8`!}kU!s{/a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-<a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-;a!y-8a!y-R!#7qXg!#7q%e!#7q8d!#7qgd!#7q/d!#7V$c!#7q5!sA'!#7qIf!#7q<h!#7qai!#7qdc!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P<d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P;d!}P8d!}PS!sy/e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk<e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk;e!xk8e!xkP!#7;Xk!#7;%i!#7;8h!#7;gh!#7;/h!#6x$g!#7;5!sA'!#7;Ij!#7;<l!#7;am!#7;dg!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}5<h!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}5;h!}58h!}5Q!sw/i!xP;i!xP;i!xP;i!xP;i!xP;i!xP;i!xP<i!xP;i!xP;i!xP;i!xP;i!xP;i!xP;i!xP;i!xP;i!xP;i!xP8i!xPN!#6]Xo!#6]%m!#6]8l!#6]gl!#6]/l!#6B$k!#6]5!sA'!#6]In!#6];40!#6]`41!#6]dk!|r;l!|r;l!|r;l!|r;l!|r;l!|r;l!|r<l!|r;l!|r;l!|r;l!|r;l!|r;l!|r;l!|r;l!|r;l!|r;l!|r8l!|rO!su/m!x5;m!x5;m!x5;m!x5;m!x5;m!x5<m!x5;m!x5;m!x5;m!x5;m!x5;m!x5;m!x5;m!x5;m!x5;m!x58m!x5L!#6#W43!#6#$41!#6#740!#6#f40!#6#-40!#5d$o!#6#4!sA+!#6#H42!#6#<4!#6#a5!#6#do!|W:40!|W:40!|W:40!|W:40!|W:40!|W;40!|W:40!|W:40!|W:40!|W:40!|W:40!|W:40!|W:40!|W:40!|W:40!|W740!|WM!ss/1!wr;1!wr;1!wr;1!wr;1!wr<1!wr;1!wr;1!wr;1!wr;1!wr;1!wr;1!wr;1!wr;1!wr;1!wr81!wrJ!#5IX7!#5I%5!#5I84!#5Ig4!#5I/4O1p!#6k$!#5I3!sA'!#5II6!#5I<8!#5Ia9!#5Ic43!|<;4!|<;4!|<;4!|<;4!|<<4!|<;4!|<;4!|<;4!|<;4!|<;4!|<;4!|<;4!|<;4!|<;4!|<84!|<K!sq/5!wW;5!wW;5!wW;5!wW<5!wW;5!wW;5!wW;5!wW;5!wW;5!wW;5!wW;5!wW;5!wW;5!wW85!wWH!#4kX;!#4k%9!#4k88!#4kg8!#4k/8!#4P$7!#4k5!sA'!#4kI:!#4k<<!#4ka=!#4kd7!{y;8!{y;8!{y;8!{y<8!{y;8!{y;8!{y;8!{y;8!{y;8!{y;8!{y;8!{y;8!{y;8!{y88!{yI!so/9!w<;9!w<;9!w<<9!w<;9!w<;9!w<;9!w<;9!w<;9!w<;9!w<;9!w<;9!w<;9!w<89!w<F!#45X?!#45%=!#458<!#45g<!#45/<!#3r$;!#455!sA'!#45I>!#45<!,0ma4A!#45d;!{^;<!{^;<!{^<<!{^;<!{^;<!{^;<!{^;<!{^;<!{^;<!{^;<!{^;<!{^;<!{^8<!{^G!sm/=!vy;=!vy<=!vy;=!vy;=!vy;=!vy;=!vy;=!vy;=!vy;=!vy;=!vy;=!vy8=!vyD!#3WX!&1[%4!&1[84!&1[g4!&1[/4!&1@$4!&1[5!sA+!#3WI!&1[<4!&1[a4!&1[d4?!{C;!&+~;4!&+~:4!&+~:4!&+~:4!&+~:4!&+~:4!&+~:4!&+~:4!&+~:4!&+~:4!&+~74!&+~D!sk0!&$-;4!&$-:4!&$-:4!&$-:4!&$-:4!&$-:4!&$-:4!&$-:4!&$-:4!&$-:4!&$-74!&$-B!~yY!&#f%4!&#f84!&#fg4!&#f/4!&#K$4!&#f5!sA+!~yJ!&#f<4!&#fa4!&#fd4C!{$<!%{6:4!%{6:4!%{6:4!%{6:4!%{6:4!%{6:4!%{6:4!%{6:4!%{6:4!%{674!%{6B!si0!%v=:4!%v=:4!%v=:4!%v=:4!%v=:4!%v=:4!%v=:4!%v=:4!%v=:4!%v=74!%v=@!~BY!%uu%4!%uu84!%uug4!%uu/4!%uZ$4!%uu5!sA+!~BJ!%uu<4!%uua4!%uud4G!zd;!%qD:4!%qD:4!%qD:4!%qD:4!%qD:4!%qD:4!%qD:4!%qD:4!%qD74!%qD@!sg0!%lK:4!%lK:4!%lK:4!%lK:4!%lK:4!%lK:4!%lK:4!%lK:4!%lK74!%lK>!}cY!%l'%4!%l'84!%l'g4!%l'/4!%kh$4!%l'5!sA+!}cJ!%l'<4!%l'a4!%l'd4K!zI;!%gR:4!%gR:4!%gR:4!%gR:4!%gR:4!%gR:4!%gR:4!%gR74!%gR>!se0!%bY:4!%bY:4!%bY:4!%bY:4!%bY:4!%bY:4!%bY:4!%bY74!%bY<!},Y!%b9%4!%b984!%b9g4!%b9/4!%av$4!%b95!sA+!},J!%b9<4!%b9a4!%b9d4O!z-;!%]`:4!%]`:4!%]`:4!%]`:4!%]`:4!%]`:4!%]`74!%]`<!sc0!%Xg:4!%Xg:4!%Xg:4!%Xg:4!%Xg:4!%Xg:4!%Xg74!%Xg:!|OY!%XG%4!%XG84!%XGg4!%XG/4!%X+$4!%XG5!sA+!|OJ!%XG<4!%XGa4!%XGd4S!yk;!%Sn:4!%Sn:4!%Sn:4!%Sn:4!%Sn:4!%Sn74!%Sn:!sa0!%Nu:4!%Nu:4!%Nu:4!%Nu:4!%Nu:4!%Nu74!%Nu8!{qY!%NU%4!%NU84!%NUg4!%NU/4!%N:$4!%NU5!sA+!{qJ!%NU<4!%NUa4!%NUd4W!yP;!%I|:4!%I|:4!%I|:4!%I|:4!%I|74!%I|8!s_0!%E':4!%E':4!%E':4!%E':4!%E'74!%E'6!{;Y!%Dc%4!%Dc84!%Dcg4!%Dc/4!%DH$4!%Dc5!sA+!{;J!%Dc<4!%Dca4!%Dcd4[!y5;!%@2:4!%@2:4!%@2:4!%@274!%@26!s]0!%;9:4!%;9:4!%;9:4!%;974!%;94!z]Y!%:q%4!%:q84!%:qg4!%:q/4!%:V$4!%:q5!sA+!z]J!%:q<4!%:qa4!%:qd4_!xr;!%6@:4!%6@:4!%6@74!%6@4!s[0!%1G:4!%1G:4!%1G74!%1G2!z#Y!%1#%4!%1#84!%1#g4!%1#/4!%0d$4!%1#5!sA+!z#J!%1#<4!%1#a4!%1#d4c!xW;!%+N:4!%+N74!%+N2!sY0!%#U:4!%#U74!%#U0!yIY!%#5%4!%#584!%#5g4!%#5/4!$~r$4!%#55!sA+!yIJ!%#5<4!%#5a4!%#5d4g!x<;!$z\74!$z\0!sW0!$uc74!$uc-!xkY!$uC%4!$uC84!$uCg4!$uC/4!$u$$4!$uC5!sA+!xkJ!$uC<5!$uCa5!$uCd4k!wy8!$pj-g022>!vc'g023Q!v|C!,4p3!w1$!,7_%O!u<%Dg024eS60p,1SQ5?O2S61Q1iO3g025E!sp&3HWF!yz%1!,7w$qO!/SD-2Q1h!s5,!sG$!-X_$2g026T!sk;3O!/N=-2Q1j!s5,!,7n,9O1S62O2S63!sy&7c!sy8iQ3k!sm%3k!sf-:O1S64O2S65O2S66!si$91!v\^Q2j!-jn'1Rg02:HS67g02:dS68g02;OS69!sL-!td%1i!zg,S6:g02;gS6;!zL&69Q2`Q1jg02<LS6<Q2jQ1ig02<nS6=!{]$iO2S6>!tI,!vb&!sD&!t%,?O<Q2Zg02=HS6@O1g02>4S6AQ!s3'TS6BQ1D!s3$?2S6C!s3+PS6Dg02@4S6E!s;'@_S6Fg02A>S6GQ6Gg02A^S6Hg02B>S6I!y\%BiS6J!tu,Kg02CLS6LQ!s<&!tm,MO4g02D3S6NO7g02DSQ!t;&Q6HO2S6Og02E5f0f2Q6=Q2xg02EgS6PO2S6QQ1K!s9%FGf0f2O2Q6PO3dg02G3!tM%f1O3O4S6Ri2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q6:f0i2=7__arith!s<$=O4i2>7liafas!sO%>Q1RQ67Q68!w{$!wT&2iQ2qO1S6S!x\&!wd&1N!,>Z$6TO2S6UQ!x_4Q6<!xA5?Q6SQ6T!xJ&6TO2!xB$!x0$Q!x8&Q!x3&Q!x-&Q6D!vg,FQ!wr$Q6HQ!wh$Q6MQ!wS+!sv$4Q6NO7Q6OQ6R!v@%!v4%!v''Uf0!ux'!um%O@g02GRg02HYS6VQ2TQ2jg02I5Q4!0#@%2sp!|V1O6S6WQ!/wB&!{i$iO4S6XO4Q!si&!uq&6WQ6XO4O2!#5O$!03I,p+054!#7b%KQ1=!#6t%5!/q}+4xO1S6Y!/qa$6ZO2Q1Tp,1S!-F-&!s];!wv$[!s]&\!s]$Q5`O1S6]!s_@2cO1S6^!s_&_!s_&!s;$`!s_@!y$%!s\$a!s\&fO1S6b!s\=5?!sW&c!sW&lO1S6d!sW=6T!sW&e!sW&|O1S6f!tf>y!sW&g!sW&OO1S6h!u?AZO1S6i!s_&j!s_&RO1S6k!w:A!u5$l!s_&m!s_&~O1S6n!s_AzO1S6o!s_&p!s_&pO1S6q!v'>2!sW&r!sW&sO1S6s!sW=3{!sW&t!sW&!}r$u!#;u%!tf4e!sT&v!sT%2YO1S6wO!#>>/!s$,!#BUW5!+$L%5!+$L85!+$Lg5!+$L/5!+$1$5!+$L5!sA+!#BUH5!+$L<5!+$La5!+$L\!x9/7Q!#37A8Q!~y$!~q78Q!~[$!~S78Q!~@$!~878Q!~&$!}z78Q!}l$!}d78Q!}V$!}N78Q!}8$!}078Q!|r$!|j78Q!|T$!|L78Q!|>$!|678Q!|$$!{x48Q!{j$!{b>!so29!vu=9!vu=9!vu=9!vu=9!vu=9!vu=9!vu=9!vu=9!vu=9!vu=9!vu:9!vuA!#3WX=!#3W%;!#3W8:!#3Wg:!#3W/:!#3<$9!#3W5!sA'O!#3WH<!#3W<>!#3Wa?!#3Wg;!{?=<!{?=<!{?=<!{?=<!{?=<!{?=<!{?=<!{?=<!{?=<!{?=<!{?:<!{?B!sm2=!vX==!vX==!vX==!vX==!vX==!vX==!vX==!vX==!vX==!vX:=!vX?!~oYA!~o&?!~o9>!~oh>!~o0>!~T%=!~o6!sA'O!~oI@!~o=B!~obC!~oh?!zz=@!zz=@!zz=@!zz=@!zz=@!zz=@!zz=@!zz=@!zz=@!zz:@!zz@!sk2A!v;=A!v;=A!v;=A!v;=A!v;=A!v;=A!v;=A!v;=A!v;:A!v;=!~5YE!~5&C!~59B!~5hB!~50B!}r%A!~56!sA'O!~5ID!~5=F!~5bG!~5hC!z]=D!z]=D!z]=D!z]=D!z]=D!z]=D!z]=D!z]=D!z]:D!z]>!si2E!uv=E!uv=E!uv=E!uv=E!uv=E!uv=E!uv=E!uv:E!uv;!}SYI!}S&G!}S9F!}ShF!}S0F!}8%E!}S6!sA'O!}SIH!}S=J!}SbK!}ShG!z@=H!z@=H!z@=H!z@=H!z@=H!z@=H!z@=H!z@:H!z@<!sg2I!uY=I!uY=I!uY=I!uY=I!uY=I!uY=I!uY:I!uY9!|qYM!|q&K!|q9J!|qhJ!|q0J!|V%I!|q6!sA'O!|qIL!|q=N!|qbO!|qhK!y{=L!y{=L!y{=L!y{=L!y{=L!y{=L!y{:L!y{:!se2M!u<=M!u<=M!u<=M!u<=M!u<=M!u<:M!u<7!|7YQ!|7&O!|79N!|7hN!|70N!{t%M!|76!sA'!|7JP!|7=R!|7bS!|7hO!y^=P!y^=P!y^=P!y^=P!y^=P!y^:P!y^8!sc2Q!tw=Q!tw=Q!tw=Q!tw=Q!tw:Q!tw5!{UYU!{U&S!{U9R!{UhR!{U0R!{:%Q!{U6!sA'!{UJT!{U=V!{UbW!{UhS!yA=T!yA=T!yA=T!yA=T!yA:T!yA6!sa2U!tZ=U!tZ=U!tZ=U!tZ:U!tZ3!zsYY!zs&W!zs9V!zshV!zs0V!zX%U!zs6!sA'!zsJX!zs=Z!zsb[!zshW!x|=X!x|=X!x|=X!x|:X!x|4!s_2Y!t==Y!t==Y!t=:Y!t=1!z9Y]!z9&[!z99Z!z9hZ!z90Z!yv%Y!z96!sA'!z9J\!z9=^!z9b_!z9h[!x_=\!x_=\!x_:\!x_2!s]2]!sx=]!sx:]!sx/!yWY!,~D%5!,~D85!,~Dg5!,~D/5!,~%$5!,~D5!sA+!yWJ!,~D<5!,~Da5c!yWh_!xB=`!xB:`!xB0!s[2a!s[:a!s[,!xuY!,u`%5!,u`85!,u`g5!,u`/5!,uE$5!,u`5!sA+!xuJ!,u`<5!,u`a5g!xuhc!w}:d!w}-!0tK2!1Bo;45O6S6x!wA1Q29!t7$!v\$p+05R!vH%!0kV0!sI%!s~'!w/$!0k\+!sC,!s?$!xV$39!wU&!s3$:!sL-p!sL-2QQ!t^++05c!wS%3;!sx+!0I~,!v,%!,6T1!/;R25e!/R<?!s$'!uW9d!uW/c!uW2d!uW'c!uW/c!uW2d!se,!uW7d!uC/d!uW6d!uWDf!uWF!~$Yj!~$&h!~$9g!~$hg!~$0g!}e%f!~$6!sA'!~$Ji!~$=k!~$bl!~$\!yy5f!yy/e!yy2g!yy'f!yy/f!yy2g!se'f!yy8g!ye/g!yy6g!yyDi!yyG!u//h!u/'g!u//g!u/2h!u/'g!u/8h!ts/h!u/6h!u/Dj!u/D!|$Yn!|$&l!|$9k!|$hk!|$0k!{e%j!|$6!sA'!|$Jm!|$=o!|$a60!|$]!yQ'j!yQ'i!yQ/j!yQ2k!yQ'j!yQ8k!y=/k!yQ6k!yQDm!yQDf1!u+,l!u+'k!u+&B!s?&mQ5WQ28Q2k!wb$!1TL,!,=:'1O1S6y!x@0l!x1$7!sp2!,%601Q!,3P'6zO2S6{!t6&!sr'g02JHS6|!sw=5E!ti04q!st%}!sf+KhS6~!t_N!,:++70!t\'!st,MHS71!stK!-v70!,/k&O1S72!t3,3!u6,44O1S74!t;+NhS75!u1M!s|/6!s|&!st-PFS77!u1N!s%$!/Q//2S78!0<r%62!s~+QdS79!s~S!t+&!1a5/!t0%:!u0$m!xq/S@S7;!t0/!w8Ku!t,5<!#3f&!$_v+!t7,TXS7=!t7-!~W/!#6fY6!&Zn%6!&Zn86!&Zng6!&Zn/6!&ZS$5!&Zn5!sA+!#6fH6!&Zn<6!&Zna6!&Zn\!xl+o!#4G+!#4'1n!zI560Q!#3e3Q!#3`$o!sT8!#3`'!~]'Q!#3N$!sT9!#333Q!#3-$!sT:3!}V2Q!~G%!sT:!~+3Q!~#%!sT:!}Z3Q!}U%!sT:!|~3Q!|y%o!|y260Q!|J>Q!|E%o!|E846Q!/%Wb6!/:i%6!/:i865!|Th!/:i/6!/:N$6!/:i5!sA+!|TJ!/:i<6!/:ia6!/:i\!/%3e6!/:i%6!/:i869!w\h!/:i/6!/:N$6!/:i5!sA+!w\J!/:i<6!/:ia6!/:i\!/%3e6@!w\&>!w\9=!w\h=!w\0=!wA%<!w\6!sA'!w\J?!w\=A!w\bB!w\]!/%3d6!/7I%6!/7I86!/7Ig6!/7I/6!/7-$6!/7I5!sA+!w\J!/6}<6!/6}a6!/6}]!/%3d6!/6}%6!/6}86!/6}g6!/6}/6!/6b$6!/6}5!sA+!w\J!/6}<6!/6}a6!/6}]!/%3d6!/6}%6!/6}86!/6}g6!/6}/6!/6b$6!/6}5!sA+!w\J!/6}<6!/6}a6!/6}]!/%3d6!/6}%6!/6}86!/6}g6!/6}/6!/6b$6!/6}5!sA+!w\J!/6}<6!/6}a6!/6}]AQ4Bg02V!uA$!00W++06M!#Q=$!%@r+6NQ5cQ2mQ1v!uu&O5g02WH!uT$!sa/Np+05m!sa/OQ1_!sa${!sF$O1O5fP!sz%!%7H$1D!%622g02X^S7>Q1Df1O2S7?Q!%;D+Y<S7@!%6A6g02Y`S7A!%6]8!%6t?Kg02ZDS7Bg02ZkS7C!xY$3O2S7D!%7%%S7E!skA7D!%7a+1mO2S7F!sa+GO7Q3?Q6GO1Q!to:!t,O6y!%8h'O7O8!%8l:i2?4__x!2$1$?S7H!ti$!%Be%f0O2S7IQ1jf0!t~&J!#{+%!sE$!w>$KQ1jf1!t>%2!yz-?S7Lf0p+06!x8$HO2!%9{$i2@;!%<s%_de!%=W$@O2!x{,PQ1XQ5WQ1cQ28!x~%2O2Q2k!|m0O!|m%NO3!y}$[N!z6&PO1!y]&PO1O2g02\0S7M!{z$D!sJ83g02\SS7!sh:O2Q!sA+Q!sA+QO1O2Q2xQ!t%2R!sH+RO1!#}uY6Z!#4w%X!#4w3xQ1=f4Q1!29P4!#\H,!28l57O!%55$7P!sb7!2:41!,jA,!29l-!s{5!20\%7Rn010!s#$20!0<f%!#6daW!#6d/W!xZ%V!#6d5!sA'O3S7S!#6gGY!#6g<[!#6ga\!#6gY1!yY0S!yY+SO1O3S7Tg02]0S7Ug02]QS7Vg02^YS7W!u,&Ug02__S7X!v/$g02`cS7Y!uP$RQ1Dp,1S!s0%Q2Y!s9'!/`b%!s4%+06!sH'!vz/!&$>$6SO3!sC'v!s=&!s6'{!s6+ZQ1DO1!25f&!s$%g02a@S7Z!s0$bGS7[g02cJS7\O4S7]O3S7^g02dNS7_g02eVS7`!29L4!s%Z6SO1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yQ50!-6$$f^S7zQ7`Q!sD%{g02gfS7|Q5VO1S7}O2S7~O4S80Q2RQ7VQ!v&$hnS81Q7z!s%${g02j6Q!v;+!t1$82O1S83O1S84!2P-$85O2S86Q7}O2Q2sO2S87Q5R!s[$jO1Q7|Q1iO1O4S88!t:%g02k>S89Q32g02lFS8:!sL'!sT/;!th+Q86Q5VQ2k!t[&!tN%<O1S8=O4S8>!s~+m8S8?g02n@S8@Q!uB&{!s|$^O1O2S8A!tr&BQ5R!}o$1Q!,~=%8CO3S8DQ8@!t>&6zO3S8EO2S8F!tZ-B!uT:G!sJ&8?Q8@Q7{Q5b!#5F0!2Tr+8HO3S8IQ!t'%J!t',!s\%2m!u_'!uZ$KO1S8LO4S8M!t1';!sY01^!sY-!sT$NO1S8OO4S8P!sY'9Q32Q8:Q8LQ!s@%QQ2ZQ7V!~K$8RO3S8SO3S8TO3S8UO3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[g02oFS8\!~h'!'#w'Q5Wp+02Ng030TS8]Q1DQ5W!}k$K!s2%f0O3i2A1zpB012A!#BG;Q!#B8+!#?d?g0312S8^Q!#?o%J!t5$VO2S8_O3S8`g031US8aQ8`!%QiA!#?s$!t{,1Xf0!sq&bQ8bO3!#?G$f0p,1SO1!#?>$!#?/$Q60!u^$!%[{$cQ5?Q2`!%T~$8cO2O2S8dO2g032<S8eQ5WQ8d!uqH!#D~8!#C0Z!vE23WO2S8fO3S8gQ7Bg032_S8hQ1!sG'!~?%iQ10!-2U$3S8j!#Dh&8k!#DhD!#FYAQ7B!w\/!u0@`Q6LQ!tj%8iQ1<O3S8l!#E@E!xC-gQ7I!/J-%0!ur&!0DA$S8n!#E6,Q1Xf1!xf&oO2Q1jQ8o!xI&5XO2S8p!#EJ2!y%%p+04g!#EF&!#E7%3O6O8Q2AQ6A!2/E$8qQ8q!t:$KQ1?Q8!y9$rg033BS8s!|_&VQ1TQ1Xg034BS8tQ!#<R$XQ!#<MRTQ!#<M4!/Vr$6!~E$uQ!#<P-U!#<P1U!#<P:Q7ZO3Q7[Q7\O4S8vQ7yO2Q50O2O1Q2qO4g035FS8wQ8qf0O2S8xO!#@D$Dg035hS8yf0O1Q8tQ8vQ7~O2O3O2i2B2bs!wv$BO2eQ!#?O+Q7]Q80O4eS8zQ7UQ7VQ7^Q88Q8Zg036eS8{!sQ'!v5$3WQ1X!#{I'c!#?O$1f!}>%|!xI&}p+03!};&p-0!}>rg038:S8~!sE7f3O6S90O7S91!|P,E!{&Ci2C4__p!#MJ$CS92!u+&!{>$f1O2S93Q7K!zV/!s+$CS94f0Q3Y!zb,3!zb/S95!#49%!%aV`K!}X$f!%aNB!/PZ%WO2!%aV&!s+$>S96!wS+!s%%!uS$!#T0538^S97Q1DQ!s+/!t{&f2Q!#TL$2O2S98O4f2!sA'O4f!uJ+O4S99!xLBg039<S9:!xhO!x`:4O6S9;!#59AgQ7B!#:_&RO2S9<!#6j&9=O7!t@R5O6S9>!t@G!#6S+0!$,P$3S9?!tH+@O7S9A!#89-!{pP!yIA!%lH'2!s%O1!s%Rr!#P[<!s$IS9BO2S9C!#;j$9`S9!zW$!#Z&%PO2S9E!uC&45O2S9FO3S9G!vb+!wk<6O6S9IO7S9J!v~+!wxR4r!-Yo%6NO7O8!#3KDD4__x!#Ok$D!#3Q$i2E4__p!s:%Ei2F4__p3!s4$F!}C4bQ1gf2Q1hQ8m!ze&KO2Q1gf3!s;&41O2S9LO!$\l&hQ9BQ2Vf2!v;&MO2S9Nf5O!0[0%f2!#<{$9O!%vs+!uL$!#<S-!#5%0D!#5/$!s+$E!s+$Ff0Q4!sw$3}p,1SO2S9PQ3Up,!%mi$Sp+04Cp+04KO7!#5T0Q!#8R/!u]&RQ6@g03:CS9Rg03:oS9S!s?$jO2S9Tg03;XS9Ug03<DS9VQ1DQ9TQ!sJ&lO2S9WO3g03<mS9XO2O2S9Y!s|%Q9UQ!sW$g03=YS9Z!s1%>BS9[!sd$8O2S9\!sr'!%xO&S9]O3S9^Q9TO3S9_Q9XO2!#5r&O3O3!#7\'!#5q<3!#5q%3O2S9`O4S9a!#5t<b!#;BY9HQ9>O7S9c!#39wKQ7B!}0'!2zJ%2S9d!|z+e!sfA9dQ6LQ!#d-+9fO7S9g!#FG_7D!}K$^Q!#H0,g03>kS9h!tB&!}h/!u,'1O3S9iO3S9jO3S9kQ8_O3S9!#FS&S9m!uABlQ6LQ8g!#G',!~\C!~T%i2G4__x!~@%G!~b%!{d01gQ9N!y<%!0dX+!#<?$oQ1jf2!#el$9pO2S9!#FK$hf2!#BR$f2Q1cf3Q1fO2S9rO2S9s!#BP$9tO2S9uQ1jQ9tQ9O!~>DG!~D%!~8$!}~%!#Ch&!}~$p+06MO6!~'/O:Q2AQ!#H1-8rQ!#G|2!#EM%87O2Q5R!#F2$!|t&4Q!#F$+Q!#E{0!#U>%2O3S9v!#_'%!#E}68O4eS9w!#E},;Q8YQ6>!s|'tQ7]!su,S9xQ9xO3!sn4;!sn$y!sn->Q8Xg03?!#c$$=!uC$T!#i'2S!#3r$zQ8}!&'^&=!v}%Q1TO2!#Q&+!#Fm5!#39%8!~f1{!#D,H!{e&`Q9!#PN,!#4z$|Q9dO3O3S9}Q8a!|72Q!|2+9|O3O3!{l&~!#TZG!{6%!zt'!#Tc%Q8b!v-%f1!v'$:0!zX&0Q1cf1!tc$O2!zR%:1!#U+&!z6%!#mP$!yz$!#O/18!#eL%1TQ9zO1Q1TQ8}!#l5$3?kS:2!wY'!wV1T!tQ%3O1Q1=!z[?Xf1Q2k!z@87SO3!z0,i2H1b!s3$Hg03@G!{C+:3Q2kQ8uQ8uf5Q!#Yr$8u!v8-!#Ok,!$}U$6UO3S:4f0O!~j%A!yI&8uO2Q60!sd$!#Wx1kO1S:5!uK%6O2Q8eQ8uQ:6!#Ws~!#Ws9!#u+/u!#s}'S:7!#u%j!#7\/9!#BF-!#VoNjf0!tn$S:8!#AH$!#tj'3!#VF4Q7S!#5-$!z<0!#WB+!wa$1j!w;%O2O2e!#Va%!z9%!#RR/T!#RR%!{Q$O1f0O6i2I1H!sz$I!#6$M6!sj+!za;!sO&=!#Tx$!#5s;>O4eS:9!#5',FQ8Wg03AQQ1_Q8}!tC$|Q6zO2S::!uB$4!s,'fL!y{I!#=Xa!#^\'1^O2S:;O3S:!#NG':=!soA:<!#=&1!y<H1hf0!#4O%!tB$>O2S:?Q1jQ:>Q8m!y<&!#bY9S:!y5&!xh%_!y6%1_!xz'4:O2S:A!yB$!va'!#II/!#Fm&Q9RQ9T!#Eu'!#FN,kO2S:BO3Q!#FI$!#EL+S:C!#94+!#D_C!#D@[9eQ9IO7S:D!sg+9m!#@|J!#@t/B012E!ut3!#@s$9of5O2S:EQ9u!#?}F!#KC$f0Q1j!{G%1mO2!#@8>!#K=/!wv'8}O2e!w[9!vz~!vz/IQ9fO7S:F!#Q8I!|3$9k!$'v&!}`$GO3S:H!|R$g!#QAK!wePf5Q9pO2S:!#f@%Q9s!tJ&JQ9O!#DwH!wx,hQ1i!#;F$2S:K!w{OQ::Q:AO2eO<Q!35b&!#CZ%8BO2S:LQ8CO2!s<-6O2S:M!#?U%N!#RS&Q:M!u6&O!s4$L!#Ea$2!#635FO4eS:P!#63,GQ8VQ!#cz5_!#cY$95Q96Q9QQ:!#G7PB!#G7;!#Fp?G!tn$Q!tn-JQ8U!#`Z8!{=u!zv-!#`89!#Yr97O6S:R!#7uAH!#8f55bO2O3S:S!#N7S!{R6B!#Y[6!{[%:IQ2bf7!z3$J!#Mp$!tI$2!{TO!s+$F!{Z&!#8_$8HO2S:!#>m4U!#Nr$:U!#>+&2Q!|&A8!|&0!{t27{O2S:V!t<$Q!{^'!{S&V!u?+!yc4J!yc$W!yc-MQ8TQ!#ya-!$=D,TO1!s0,f6!#Fs%!sB-D!$-a/UO1!#Fj,!#ypbQ7DQ8aQ!$<5'!xpAS:X!t]+f0!tU%1!s>$Yf0!tn&VO1!#yM4!uD-!#HZ1mO1S:Z!#HZ$[!#HZ$!sS,:[!#Ha~!#Ha?!#G]/x!#G],S:\!#Hiw:!#HiOS:!y<%!#Hl,zO2S:^!#Hl15!#Hl2S:_!wq/p+06K!#x=:!#6qH!|3%`!{u%1Q2m!#H'>L!#H'AM!|I$a!#Vx0SQ!#VB/PQ8R!|[/!$F>-T!$7g'TO1!#PP'!sB-!|[+{!|[;:XQ!{5%{!{5=!sv+!zr+{!zr4:]Q!w2%{!w2-J!w2[:`Q1^!w#FO!w#BP!w#$b!vm-!$/i'!%<9%!#Z}&8LO2!s1'!s|$S:c!su4QO4eg03BhS:d!sw%O2S:eO6!s$7g03CIS:f!sh/!$1O%0Q8[O3O4S:geQ:gg03DPS:h!sy$!t@'VQ8vO3S:i!s['Q!s/'P!$2q2!$3'+!$3^&!$4H+!$4u&!$60&!s\-8!t],!$2u'!s$5S:jO3S:kf0O4Q!uD+VQ8vQ:kO4S:leQ:lg03E^S:m!#Yi&Lp+06YQ6ZO2S:n!&MA<6YQ6\O2S:oQ6]O3S:p!sG6_O2S:qQ6`O3S:r!sG6aO2S:sQ6bO3S:t!sG6cO2S:uQ6dO3S:v!sG6eO2S:wQ6fO3S:x!sG6gO2S:yQ6hO3S:z!sG6jO2S:{Q6kO3S:|!sG6mO2S:}Q6nO3S:~!sG6pO2S;0Q6qO3S;1!sG6rO2S;!%Il$S;!vh7tO2S;4Q6uO3S;5!sG6vO2S;6Q6wO3S;7!sG52{O2S;8Q1Tp!#36$O3S;9!sN6~O2S;:Q1`O3S;;!sG6zO2S;<Q1TQ:!sm&=Q67O2S;>O2S;?O2S;@O2S;AO2S;BO2S;CO2S;DO2S;EO2S;FO2S;GO2S;HO2S;IO2S;JO2S;KO2p+01RQ:mQ:pQ;Kp+01N!s4$rQ;Jp+01J!s4$tQ;Ip+01F!s4$vQ;Hp+01B!s4$xQ;Gf}!s1$zQ;Ffy!s1$|Q;Efu!s1$~Q;DfqQ:mQ;1Q;Cfm!s1$3Q;Bfi!s1$5Q;Afe!s1$7Q;@fd!s1$9Q;?p+06P!s4$;Q;>p+06O!s4$=Q67p!$Vj%O4!s$A!vq,!|M$Q!$2q'Y!$2qSU!sH&:4Q!$2Z-V!$2Z1V!$2ZH;LQ7{O2!~&1:o!tr&;L!$B^+5FO1O2S;M!sT4q!sT7b!sT%N!sT4s!sT7e!sT%O!sT4u!sT7k!sT%P!sT4w!sT7{!sT%Q!sT4y!sT7N!sT%R!sT4{!sT-|!&cp$;S!sL4}!sz7n!sz%T!sT3;0!sT7g!sT%U!sT42!sT7q!sT%V!sT44!sT7v!sT%W!sT46!sT-y!sD48!sD,84!sD4:!sD-A!sD4<!sD-5!sD&6!%&%1!s$5S;XeQ;Xeg03F9Q;!#46&RQ2S!#}E$GAS;YO2S;Z!&ms%;YQ6YQ7{O!{~$!s=0[Q;M!s=6^Q;N!s=5!%+9&;O!sB55?Q;P!sp6TQ;Q!sp6yQ;R!sT6iQ;S!s=6lQ;T!s=6oQ;U!s=62Q;V!s=53{Q;W!tX6eQ7y!s=6QQ84!s=6WQ8A!s=6bQ85O4Q2ZQ;ZO!#?D7!s$/S;[O3S;\eS;]Q;\Q:mQ1gQ3UQ1jp!%;?;!s%~!s%DtO1O1S;^O1!s${S;_O1S;`O2S;a!$0k%!#mn&2!{3$bQ1jQ2YQ!sJ%cO2S;d!sM&3z!vX$!1;[,OO1S;eO2S;fO2S;g!sv/!#8Q$2S;h!#dM%V!#~q$;iO2S;j!tI07SO2S;kQ1jQ7S!#p8$;lO2S;m!sM0!#9^$W!#3H$nQ1j!s8,Q1NQ;^O1S;oO2S;pO2S;q!sc1{!sc-r!sc$!s8'Q!s[%sO2S;t!#?<%!tR$vO2S;wO2S;xO2S;yO2Q:mQ3UQ;a!#Km%92Q!$AQ1j!$AQ0!$DLx90Q8kO7S;z!#f1H!#v#-!xH%{!#e{'!#]ME!$+J'gf1Q8nO2S;|!#S%$;`!#S#0!#\g$f0Q3U!v/:O4Q:mQ;dQ;y!s/$bQ;c!vCy!$/a@FQ7B!#ZX+S;}Q90O7S;~!vpI!$3L$!$=\%!$${'XO2S<0O3S<1!v~PS<!$HY,1hQ45f0O2S<3f1O2S<4!}Y'Vf1!t3&5!w>7S<6f0Q3!'$B'4n!zK~!zK/!#vYF!$UM'<7O7S<8!w-I<1Q6LQ!zm^1hf0!$TQ$<9O2S<:Q1jQ<5!zx=!wE$!v`$O2S<;!vj;!{-&gQ;x!~s$zQ;f!~s3|!'7&'!'sE$!wR~!wRP!$ZZ%{!$vg,!#3NUe!se,!w\Z{O2O2!#3O%e!#3O:z!vc>!wK&jQ;w!s/$hQ;i!wK2!#9s$XQ1mO2!s0$p+06P!wR~!wR/!${b0G!vFU!$zU$jf1!u6%!zn:!#<\$X!uW=!vF&mQ;v!s/$kQ;l!vF4!$2=/!1-@$6XO3S<<Q1uO2Q<<p+06!{,~!{,0!$1:/:!yyV!$0:$!vY$u!vY?Q<<!uS;!vU&qQ;u!s/$nQ;p!vU6v!vO&Q1zO2!s5,p!$}|$!vL~!vL-\!}yXo!}yRS<=!w%0^!}u+o!#:-8>!w++!v5+!vAB!w:&tQ67!s/$rQ;s!w:6{!w:1{!sw-M!w:7Q<=Q!t\/{!t\-!sc>O4!#YR3!#E+-g03HIS<?!#YB%Z!#YBSV!sH&7!$ze'!#FP'!#YB-W!#YBH<@Q7wO2S<A!$1y$<AQ;`O2!#I_1<?Q<@Q7xO2S<B!sO&B!sO=82O2S<C!sO&C!#8F$!sO83O2S<D!sO&!%2F$!sO9<O2S<E!sO&EQ!4GM,!sO2KO2S<F!sO&F!zn%!sO8NO2S<G!sO&G!sO'!#U<2S<HeQ<Heg03IMQ<@Q!#T}$2]Q1DO2S<IQ2U!%&9%7wQ;`O4S<JQ2RQ!s@0x!s@&K!s@382Q;eO4S<L!s@43Q1mO4S<M!s@4<Q1uO4S<N!s@4KQ;oO4S<O!s@4N!s@&PQ2ZQ<IO1S<Q!#RZ1<RO2S<SeS<TQ<S!{j%eQ67eg03JV!zn&[!znTW!zU'!#8y,!'zq$6W!%&L1X!{&2X!{&HQ<QO2S<UeS<VQ<UQ:mg03K_S<!#o-&Z!u2&\!u2TX!sH&<<!tv0Y!tv2Y!|zJXQ2Ug03LgS<YQ2xQ8@Q!%%t$1mO3S<ZQ32O4S<[O4S<\Q1gQ!u9-!sc$Q!s^+!%$}$8CO3S<]!s^&^O4S<_!s^?E!sP&!zK$a!sP?D!sP&bO4S<c!sP?I!sP&dO4S<e!tLA6PO4S<fO4S<g!uVA7yQ2d!v6&h!s^&iO4S<j!#St$<kO2S<lO2S<mO2S<nO2S<oO2S<pQ:m!~H&5TO!'ZD$fQ8pO2S<q!#<<a!#OQP!$1y$<1!$1y&0O2O3S<r!#G%V!#O7'1XQ<5!sr%!#F|9!'PN+0O3S<s!#?4m!#NAJ!up+7FO3!v%$!$\O'<t!unQ:!un$!uk$1mO2!x7&u!uq8!#N9+!uq%v!#=-2!#Zx'XQ8tQ<XQ7yO2S<w!vn&!t9'w!t9/xO2eg03MmS<yQ<XQ<ZO2eQ2xp-0g03O2S<z!zu&<[O3g03OOS<{!{>-g03PSS<|!sL-S<}O4Q!sv&}O2!%>R,101eQ<\eS<~Q:mQ<_Q<o!{8,!03>&!$6C0X!$y^&=!%+i%=1!03<$=!$<J%!uP'=2!$>g$8pO2g03Q0Q3iO1S=3!t,&3jO2S=4g03QUS=5Q1e!%4#$=6Q!'`Y%eO2S=7!sU&2sO!'`r&!t=%8!$8r-S=9!u+'!s\$:Q67g03R=S=;!t$%f1O3pB0000i2J2Ha!xh$JS=<Q!sS$!t4'!t%$=!x`-JS=>g03R!15`$5?O2S=?Q!2MZ%i!s7$!s1&61O2S=@!te1AQ!uQ%3QO2S=BQ!uF+3Q!uF+3R!$;70S=C!tc&!u3%3Q!u3,!u,'D!u,0!sh0!sF$E!tF&!v,%FQ=7Q=:!vw'f!t>3G!t>01e!t>5H!t>0!sh0!sF$I!t>&64O2S=J!u^,64!u^+65!tF3K!tF064!tF5L!tF0!sh0!sF$M!tF&40O2S=N!tF,40!tF+41!tF3O!tF040!tF5P!tF0!sh0!sF$Q!uf'!{q$R!uf-2!uf,3!tF3S!uf12!tF5T!uf13!tF3U!xF'yO2S=V!tF,1y!tF+1z!tF3W!xN1y!tF5X!xN1z!tF3Yg03SRS=Z!~o4h!$Y{-S=[!|R$!sn&=[O2Q==!|k'!#3T4j!sc/!s`$!u11Q=ZQ!0?}&=\!}&'O!s|/5P!ud3]!$EE51!$UZ'!$UT'!$UQ$mO2S=^!s:&:BQ9^O3!$U_%!#:S&!$t%G4Q9`O4S=_!$sw1!sR9!$tU$!|:$!s\$af4!$ha,=bO4!#SsC!s=9!#>iK!$Ij%C!u{$|O2S=cQ9j!$hm&=!$sv&!$KdB!t>G!$@X-1!$ry+=e!t24EO8S=fO8!tDC!%#4,!#k;m!t}%=c!#>}&=gQ:R!%+G[9e!$NW:8O6S=h!#X`J!w{/7DQ9<O3S=i!tr+jO8!s$%!$N^Li2K4__x4!s4$K!#A9%B!$Nl?1D!~x'XQ1Xf3!$n#$!$eT-!}H$9o!}:'k!}v&!#A=$!%%V$3!%%V$=lO2S=mf!s2$!$v},!s6$of!2kj%!s:%!|0$pf9!#3X'1Xf4!#?N%!~S/!s+2!#C/&!$P>-K!#CA$!s+$!$PD,jp+06k!#Bc$3YQ42p,1!#FT'6k!#4c6k!#4c3f2p+04ap+05=p+06cO!wC%=i2L9__sat5905!s9$Li2M!s9+!$x&$Mi2N!s9+!$Z-$Ni2O!s9+!$Q=$Oi2P!s9+9!s9$Pi2Q!s9'1!%8z$Qi2R!s9+!$Er$Ri2S!s9+!$E8$Si2T!s9+!#\@$Ti2U!s9+!'t>$Ui2V!s9+!u4%Vi2W!s9+!u4%Wi2X!s9+!u4%Xi2Y!s9+!u4%Yi2Z!s9+!u4%Zi2[!s9'2!u4%[i2\!s9+!u4%\i2]4cstr!s4$]g03TCS=qQ!#EM%!&EN&DQ2tQ1iO3S=rO1S=s!s<&!x&3Y!#:L0t!sG$cQ2tQ2rQ=t!#9`%!$r}%!s6&!%\&+g03TdS=v!s@'Q=8!#I_+60!t<4Z!t<1w!t,&x!#=A$=x!#;8/g03UKS=yQ!sN&Q1j!uK&2S=!$Az$!s7$!t66[!t61{!t6&|!|E%=|!sk$!t6-V2S=}Q!sN&Q=r!va'!{R5\!t$1~!th&i!v0-VXS>0Q!sA'!ss+!tu6]!ss0>!x0&>1!ss'Q2rQ!s<'!sh9^!}14Q1DQ=q!#Hk+>!y%-5?!y%%>3O!%`Y%!sq%X!$Vb&r!s^-4O2Q6!%a^,S>5Q=v!sG-!#K^&!s4%7Q1gQ=@Q1jQ61!s:$!v~'S>8Q=y!s_-9Q1j!tZ&!#51$!s4$6!+1M%!+2+$!sd-:Q=}!sd-;Q>!$O4&>4!w@-S><Q>!+2t,>=!sO,61p,1S!sP,>!sa$D!t:$Df5Q6=g03W>S>?g03WdS>@!uO'O2Q>7eO1S>AQ!$V?,!sA%S>Bf=Q6=Q>?Q!sY%!z~%Q=8eS>CO1S>!%nc,8O2S>EQ1jf8!zN%>FO2S>G!#Un'!#C&D!#Bw&g03XES>H!s1&n!s-%YO!%55&>IQ9WO3S>J!#CO,!#Cl$^Q9Z!s/$[!y$%O2S>K!%8r$>LO3S>M!#^}%!#Cx@8!#CQ'=_f4Q=bO4!#C&E!#?k[!#Bv$4}O2S>N!#>&&>OQ9I!#?vE!s=8g03YmS>P!t`U=eQ8aQ6K!#\9&6S>Q!#@IH=d!%/5+!%/+$=eQ7DO3S>RQ>NO3S>!$h2'8!#BEY!$iXB!tL%=cQ8f!#[e%!$'p'>T!#Cc[=hQ9f!#CHJ!$j}18CO2!#]@2>U!#CMT!#CEQ!}M'3O2S>Vf4O2Q=rg03ZQS>W!#3/&X!#;}-f4Q9r!#6j&!#;n&f!~f$Yf5!#6$+Q1g!$l4$!sY$3WO2S>Z!2xD%Q1gf9Q1jf4!$;f$>[!#CQ%Xf4!#[f+!#CQhh!$#P%jO2!$A>$f;!#4#%\f;p!$7V$6jf<f2fAp+05<p+06b!#C1&!s+$@i2^2H!#?s$^i2_2H!#A-$_i2`2r!s>%`i2a2q!s2%ai2b2H!#@q$bi2c2H!#A8$ci2d2H!#AW$d!sh'e2H!#B7$e!s+$3i2f1q!s1$fi2g2H!#Bg$gi2h2H!#C-$hi2i2H!#A?$i!tc%!s+$I!#b?787O2S>]!#_m0>]!w,,O2e!#a?&]!#b7'Q!#b2+^O3Q!#b,/Q!#b$+^O3S>^!#b$'>^!#b$5_eS>_Q:mQ<aQ<n!#b$+=1O2S>`!t`&=0Q6z!#cy&>a!#8];!#8Z1:BQ9_!#7N3S>b!%#'~!%#'&7E!%'#$>!%'h]:RO7S>d!#O\N!%Fj+>e!~}X!$w+E1gQ7Kf5O2S>fQ1gQ>Vf!y^$!yu-!#OX&4!#OX0!}fL!#N38Z!#N3/!#N/%Z!}^&4Pp+04lp+06RO!#JN$!}X&S>h!yI2!yRE=^!yR,S>i!sE&>i!y^,O3S>j!y`O!%^3O9>Q!%]8>9IQ9@O7O7S>k!#XIC!tGP!#;dH9GQ9FO3S>l!z3$!%7s'>m!u&==h!t$A!sr&!%^f'>n!uW%o!|O[!%$v;9O6S>pO7S>q!t&Z!t#::O6S>r!%2\$>s!}nI!%&/%!}n,t!#=oY!}p0i2j4__p!#ZP$ji2k4__p5!s4$ki2l4__p6!s4$l!{{@b!%\t$!%\~&4Q!%\s$S>u!sB&6!#7I&l!#ZI$>v!#9C'!#=y%>vQ41O!$-,$>w!#Z}/4!sZ&xO2S>yf9O2S>zQ1gf;Q>[O2S>{!t+&1Xf4Q1cf5!#sQ&>|!#8`+!#>IQ!#3a/!s+$j!s+$k!s+$l!#>U-ZO2!%^@'Q48O2S>}!#5:%!s4%~Q!%^P,!#4:-Hp+04L!#4D&6RO=S?!%ka-!#x>886O2S?!%v#%?!#=$+?1!ud,O2S?3!#='&8E!#='6`!#='=`O3S?4!#=''?4!#='5aeS?5Q:mQ<cQ<m!#x,3_!#AY$?6!%c2$?7!tv,6!#>x+Q=3Q=4Q=6Q=9Q=<Q=>Q=?Q=AQ=BQ=CQ=DQ=EQ=Z!su'!t1'_!#ko-?6!#lJ2JQ=KQ=LQ=MQ=NQ=OQ=PQ=QQ=FQ=GQ=HQ=IQ=RQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ=\Q!#lV&!{G-!$#K1!%`w>98O4S?8f3!#kt6a!s=/S?9!#kU~!#kU$=cQ:;O3S?:!#j32!#j-G!#?}Z=g!#Pa0!#gu&!#4[Y!#K=2!#f1&2!%$-$2Q!#g>-9Nf4!#X_$=pf6!yK,Xf3!#f`>!~d>f0!#fA1Q?6f<!#eq+!%77/L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!ux%S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]Q=q!|s,;Q!#bw+_!#Mi'!|$$Q60!sN,<!#\u,?=Q=v!sA,>!#bR/?<O2Q1jQ?<!#Z%%!s['?Q=y!s[,@Q!#aw-!s[%hQ?<!#\h0?AQ=}!s[,B!#`Z+?6!#\g-?CQ>!t{-D!sN-<Q1_!sN,E!s_$!s=%DQ>2Q>5Q>6Q>8Q>9Q>:Q>;Q><Q>=Q!#]70Q>AQ>BQ>DQ!#[s0Q!#Ce:9W!s/&>H!s+$IQ!%NK$!sC%]Q>L!#[&F!~z'!s6'!~{$?9!#[/]>OQ9>!#ZOZQ!#Y\J?:Q8aQ!#Y@d9IQ!#X`/!#W:&!~jjgQ9of3O2Q!#Vc,f3!~w$Q1XQ>Yf4!#VQ0!#?s%f3Q3W!3R:'!s:+!#V:@!#3'AUQ!#Ui&!#Ud,!%C50!s+$!#St$_!s+$`!s+$a!s+$b!s+$c!s+$d!sJ-!#U/%!s+$!+iK$g!s+$!+hx$!#TpEBO2S?F!#Tp0?F!#Tp68D!#>k6b!#>k=bO3S?G!#>k+G!#>k5ceS?HQ:mQ<eQ<l!$@+,c!t]%:T!#>M$!$=1`!&1L,!#;gE!%Jf+!$<{N93!#9F+1!%Gu%!y54C!$oB/lO!$Wtn!$n{J!#aT2H!#aT3!unP;|!|1&1!%Jx$!|10!un0U!un:!$?c8{O2S?I!vg&!zX'I!t2,!zX-I!zX7d!zX>dO3S?J!zX,J!zX6eeS?K!zX$gQ<k!zX$gQ>`Q>aO2S?L!u%&!&Js$2S?MQ!+t4%3ZnS?N!tF+1TQ=1!%e}&6PO3S?OO2S?P!#VR7Q!#9h;!$2[$oO2S?Q!#VZ,?R!#::;!#nE%\!#::%TO3S?S!s^+T!s^&!s/,R!tB:qO2S?!s:'?QQ=!$3w-!sX1?!#XN,?SO3S?V!sP:!t&&pO2S?WQ!sM3?R!#_W,?X!$PF1!#Y'c!#VFE!%PR,!|Z@gQ7BQ!&2w'!#<iD!#YDP7E!#Ze$!&7UF!#[gQIQ!#Yc>:RQ!#Y6$!#Y3\!$37/!sdQ7EQ>p!uhF!&+SC>eQ>t!%[T$!#Xd<S?Y!#533!#cY<B012j!s+$k!#XF?hQ1XQ9M!#WI$?Zf0!#4s$8mQ9MO2O2!#XO$Q7K!#6<'3WO2S?[!#XO,4Q1hQ?[!#XO'!#Y'1>x!t+&\!#SQ%]!#Y-,?\!&7]$?!#Lv$!#Y--5!s]$O2S?_!$4W$gQ=pf;O!$4u,6O2Q1jf6Q!6'k1!#YD%6Q1cf7!#YD&?`!$6P&!#7L%`!#Vn-!#Ae7!#YbaS?a!#N9&Q>}Q>~Q9P!#Y<31[!#YA4!#f_&>S?b!#<i/:mQ?MQ?O!$iT%!#<l2!&G^O8_Q7BQ:!~s'!#<::Q?M!&GV0g03[nS?c!#92'=1Q2kQ!#hMF!#gqO!#frD!#dcD!#d%D!#cGJ!#g8%lQ8iO3S?d!#?p1!#nDe!}i/B!#c:B>uQ>wQ>zQ!#at,Q>!&Pq$Q1e!#akwQ!#`k0!zB&68g03]=S?e!&bz'2k!|s&!%?y%1eO2S?f!,2`+?eQ2`Q1hg03]WS?g!s`+!sX'6?Q2kQ1e!&3Q&!sg$h!,2he7BQ8i!{XDf!{X'S?i!,2c&Q1=!#3f%=tg03^9S?jQ1<f0O2S?!,<m%?kQ1XQ=tQ!&-h$O2p!'j'$g03^cS?l!sg'wQ!sb%1O2S?mO2S?n!se$m!se$w!se$S?oO2S?p!#5,$!sG21e!t-%S?qg03_JS?rQ?nQ?p!sO4Df!$QB$7Q1eO1S?sO2S?tO2g03`3!sZ$nQ6=p-0Q?nO2Q1K!s1%Q?nO3eO3Q6;!z3'j!ss0j!s=%g03`YS?uQ1jf1f0O2O1i2m1y!sM$m!sS%S?vQ?mQ?m!x<&!uh%wQ?oQ?tg03a7S?x!{A,!s%,X!t@0!s19!%j;$D!t%%g03a]!tg+b@Q1X!td&4O2i2n1!t`%ni2o1n!s1$oS?yQ=wQ=w!tk&=w!u|$!s1%Q=wO3eQ:5Q?sg03bdS?z!{%&!s%%2`!{/$!ti82]!sy&2`f0O1O2!v+'{!{B&?hO<OBO<O6f0O4Q?q!#gt&!#gh$!#gz-!#gt-!#g+-!#gP:!#gDN!#I<4?QQ!#HQ'!#G89nO2S?|Q9_O3S?}!&J2C!$85,!#gj/O!$8:w!$T8/!$5y&!&I1%!$S/%2S?~Q9iO!&>7'@0Q7BQ!&IF'!t/A!&IC$!t/%@0Q8i!%m\,!#D{Y!t>ACQ!%>u'=c!#z3$@!%>j&S@2!$&c$@3!#FG\!$T?]!#WQE?~!vuH?~!&M:/!t`/!tIV!%:S$!x@Q!&LB0O!$9-b!|x5!#Ex%XQ!&DE&2!$I2/@4f!,MJ$f1Q1XQ@4!#88'Q1gQ>y!&Wc$gQ9!$T~'=oQ1jf5!#G$/f4!sN%jf5Q>ZO!$U&a!#mT+!#F8%m!#:\%DO2S@5p,1SfBp+04cp+05?p+06eO:!#>h,!#mh~B212]i2p3Hx!#=I$pO2i2q2Hx!wI$q!#6r$O8O4S@6!#Z`$?3!s+$!#XX%Q!#XS0?2O1g03cIS@7Q2VQ6z!#JS$1!#Xe%O2O2S@8e!#ZR18EO4S@9!#Z}4f!#Z}=fO3S@:!#Z}'@:!#Z}2S@;eQ<geQ:mQ<jQ!%51$!#LR'2eO2Q<q!#Le'!$|Z$2S@<!uP82eO1S@=Q2q!#[$&@>O!&NV,!%9Nk;}Q<!}rc!$|k72dO2S@?O3S@@!#5R'AQ<tO!&G<J<3Q<9!#P61<5!t#&BO2S@CQ<!%>51f0!$z/,!&GC0:mQ@<Q@>!#NLf@?Q7B!#5R+!#Er;@<!#NL0Q!#NG,2eQ2!%%Um@A!%=uI@D!t=&<4Q@C!#e+4S@EQ!%$R~!%$RA@@!%'D&?O2S@FO3S@G!#gpUS@H!u^'!%$`&@B!$zH$!#gt8S@IQ!%$O0!#MJ'Q!#ME-q!#ME0!tu%J!#ME4Q!#M@9qQ5?!#EB%!sb%K!#M@h@!zLEJ!#M@'@L!#M@42eQ!#M102eQ8cO2S@M!#M4&6f1Q!#M/'2e!#J;$@N!#L3%@MO2S@O!}i%!s<+!so%!ua%P!#78$QQ?rQ@NQ@O!sM3!#H`,5?O1S@RO2S@SO2Q?uQ@NO1!#LQ=!#L#'?wQ@MQ@SQ!#Ko^?y!}X$!#R3&2eO2Q8cQ@RQ!#JtM?{!x^&@KO<OBS@T!#J_'@Q!#J_H!$2}e!tw'!$2w2{!#IEv@@!#COS@!#ia+S@U!#Ha~Q!#K&%FO3S@V!tq'9;O7S@W!#;J_@V!#KXZV!t]&X!#FL/!#FHK!&kZ-!#F,&2Vf0!%az$@Y!#;v%Z!#F%0Z!}G&[!}G%!4V7$!#fJ&1!#fJ%f3O2S@]!sB'Mf3!si%3Q?!#E~6!#Er0!&kW$Q@!%_M$!#EJ%O5!#6^,!#E@~B212]!s+$p!#Ty%!#E3,!%OF0Q!%97$!vE%^O2Q<x!#4p%!#By8@^O1Q!#EF$1m!s]$!#EF/!#EC2<hO4!#E@4i!#E@=iO3S@_!#E@+_!#y?5jeQ1RO4S@`!%Qm-g03ci!%C#/RQ2S!s~%O2S@aQ<[Q2RQ@aQ<^!s/'`!s/'b!s/'d!s/'f!s/'iQ2ZQ@a!%GT2S@bO4S@ceQ@cQ7UQ2SQ2SQ;YQ1DO2S@dQ2]O2S@eQ@eQ2SQ!s7$p-0f0!sM+p-0f1g03e2S@f!'V&&UQ1=Q2]Q!&A:'!%J+$b!%J+S^Q!%L84_!%L8$^!%L81_!%J@1_!%J@Gf1O2!#_-$f!#]L%r1si2s1kn200112m00012112r12s!s:&2!s:'m12o!zT$2S@gQ2U!v?%Q2U!v:%!%K1$O4Q2qO4S@!uN$@e!sN687Q5RO4!&T=+S@i!sS=6Q5VO4Q2kO4S@j!sN&!s/+!sW6B!t+4k!sS<7{Q5bO4Q2mO4S@l!sN?1^!sN+m!sN=yQ2d!uy+n!zE$eO1S@oO3S@pO3S@qO3S@rO3S@sO3S@tO3S@uO3S@vg03f7S@w!yn&48Q!/TV'8cg03gBS@x!&o3&cO2S@y!#Cy%@!#4J$>S@z!#N2H!#9$[!%J{'!#GBF<rQ@!%Hn%!#8},!#McG1h!#8d$45O2S@{Q1XQ@!2P<%@!${h%1XQ@|!#GH$1XQ@{!sR&}!#89%!#Mt+!&H}0O:Q!}qD]!}qTY!}q6!+kY$6Y!}q2Z!}q2Z!%U3H@~!%Jk$A0!'E&-O2SA1eQ!s&'7U!|+$gQ@iQ@uQ!yb+1XQ2u!#{h$A!6oA$VQ2rQ2VQ3X!'`7+SA3!$DM$A4Q2uO2!s@/5Q1XQ=!sj%!#J{+`!|u+1SA6g03h]SA7!zb&A6O2SA8!#Qwf!#JQ$6M!#JQB!#rv-!u2'!#R10SA9!%#a&!ua%:!$IU'p!%#N+2t!uw%!-18%!sP%;!$IW,A<!%#N&!sB%=!$IX/A;!#K^$A;!$IX0A>!%#K&!s\%?!$IY/!s\%hQA;!$IY0A@!%#C&!s\%A!%+',u!$IZ-AB!%#C&!sO%C!sO,A;p!%#C-A!sa%D!t:$DQ=qQ!%';2`!%';4!%0n;a!#bE/AE!vc-rQAE!uz&Q60!s3,!$Db'=v!s;'!%0fBb!t41F!u[&!%e8%AG!w10Q=yQ!sI&Q!%0VAc!s~1H!s~&I!wS&I!wS0Q=}Q!sI&!%0Q?d!s{1J!sX%!wr,Q>0Q!s<'!%0L>e!sn1K!sX%AK!%0L-!s<'!sh9f!%0L9Q!~K+L!xH,A3!x&,A4!wz&!sN'M!{f/N!x$$!sA'O!{e1M!wZ&M!wZ0SAP!w]$!s['Q!{d1M!w7&M!{d2R!w:$!s['S!{:-!%0$/AT!vr$!sN'U!sN-MQA3!sN,V!s_$!s=$!$R?ZfEQ>CO1SAW!uk+f@!#K3$@!ui&SAXfM!sL&Y!sL,H!sL%H!sL+Z!$S38!s%8!#v+77aO2SA[!s:06SO2SA\!$?82!$Sp'?QO3Q!%/k&!#w21R!sS3!t5&bO2!$TM'?W!#ws+>J!sk'U!$Ak29T!$U#+!sk%cO2!s`,!tc3|!sT+!%NZ'!sq,WO3SA]!s7&>KQ9]O3SA^!#;v/!&}_2!%O&?!s+/!%NX$:O2f:!$b8,!s2/4!$Vn1:!sZ&6O2SA_O4O4f2!sI4!sY98O2SA!#Lv%!%P:9!sa;7O2SAa!s_$3!sYB5!sY&9O2SAb!%xw'!#Y8B!$469!%3HU@F!%3H1!#e+H!#|8%VO2SAc!%3P2@F!sF':!$N/$!s3$3bO2SAd!'OV,SAe!#Z5Y!$s\9<O6SAf!u0G2cO2SAgQ6LQ!%RJ'SAh!$\?~!#ZB$DQ!#HF'A!%5O%6MO3!%735?~O3QAg!vN0i!#}6|!%:u%qO2SAj!#J\GAj!v]0O7SAk!v]~Q!$'\1Ac!$'\0!}+$l!$'W-!vs69dO3QAjO3SAm!vv+!vs~!vs%xO2SAn!y}+o!z~;=O6!z@~!z@%!}e/>RQAn!yw0p!tLC!t&Ad!#3S/SAq!vy}Al!zcIl!$+~1SAr!#ei_=i!#z5+9d!%[:$As!#SuMAs!~P%!$tN+i!su'!~{$?~Q7D!~u&!$2r,SAt!$OC-!$,pXi2t4__x!%$m$ti2u4__x!%$m$ui2v4__x7!s4$vi2w4__x8!s4$wi2x4__x9!s4$xi2y5__x1!#nN$!$=>$!$-m=!s%4>3Q!%@e'Au!#D,$f5!#FQ%5?f:O2f6!$i#0;Q1jf9!#Dc%v!$i`-2VQ1Xf7!$i?$!#P\'!#GF'f5O2SAwf;!sv0!#Cm%:O2SAxQ1jf:!#Cp%Q!%BE19Q1cf8!#Hj/!t$+6O2SAyf<!t$7;O2SAzf@!sx-f;!sa,7O2SA{f=!sa/!sJ$<Q1i!&ay$Az!%A\$!$QM0Xf9!#Uv%|Q1Xf:!s3&}O!#Yb&A}!u{1!sN$Q2Vf;!$R_$!+7T'2O!$QhL!$2PNt!s+$u!s+$!7Fd$!7F_$!7%$$y!#l4$!s+$!'?f$f!#M,$SA~!vY&=O2SB0f7f=fDfKf6p!$RB$7;f>fEfLf<f4fCf3fJf2fQp+02@p+073OE!#\,-!s+$!$my%i2z3H!%_j%zi2{3H!%^p%{i2|2r!$'V$|i2}2q!s2%}i2~3H!%^\%~i303H!%^|$30i313H!%_D$3!#]F${i323H!%_}$32i332r!s?$33i342q!s2%4i353H!%`]$35i363H!%`}$36i373H!%aE$3!%Ew$zi382H9!s8$!tR%!$p-r!#_B?@~!'\M8O2SB1eQ!s&'!#]Z+jQ@t!#]Z'p,!'=f$=tQ2kQ:5g03j9SB2!#\[%:5O!$36&?!tb%>!$+6/!#MX/YQ:C!$d3P!%'2C!$_/D!'c@B!$Te%!'c@T!#7-,!'c809nQ!'bg$9u!}{&9t!$T-$!'bFZ[!|B&4Qp+06S!'bF3!xlB!'S91O2SB3eQ!s&&SB4!xj1sQ!s80kQ@r!#cX+A2QA5Q?7!#bj'A6QA7QA8QA9QA:QA<QA=QA>QA?QA@QAAQABQACQ!#^81?;Q?=Q?>Q??Q?@Q?AQ?BQ?CQ?DQ!%%@1ALQANQAOQAPQAQQARQASQATQAUQ!#VQfQAWQAXQAYQ!#UiL!#T`:A\!#TX+|!#SY+!#U$+]!#S9+!#Ur'L!s/&!#VI'!#T3'!%_G-!#Sx-!#Sv'!$o#9!#U|-!tp2=^O3!%'h'O3!$NaC!s+:Abf9!#TS,!s21!#Rn09!#Rn%5O2SB5!#T_7!sY5!#Sr$!#TU;!sW6_!#TK7!sO34Q!#UW&!#TAD!#R%r;O6Q!#QFF!#OyD!#NS~!#NS,A!%;l$Q8aQ!#MqdAoQAf!usF!#KuC!#KH,!#Gf4!$NVWt!#GT$!#GL$!#GD$!#G<$!#G,P!#Fv'4!#Fv+9O2!%`J2:Q>F!#Fl46!#Fl5Awf:!#E`69O2Q!#GX01Xf8!%2:'Ay!#GA2Axf?!#F5-:!sM${!#Ff0!#FO&!#F'%!#Eq$8!#Ed$B6QA!#xK+A|!tv1B6!#Eg%:f8!#Egg!#EaZ!#E[+A~Q!#EG2!#EB;OC!#<:-!#B4,!#Bd$z!s+${!s+$|!s+$}!s+$~pB2130p!#Df,!s2$!#D3$!#DF$!#Dq$5!s+$!#E8$7!sz,!#D8~!#D8>B!#D897eQ!s&'!#>:+lQ@q!#D83!'RR$:ZQ!#D3+ZO2SB!#yhm9|!#T-'!#yhD28!#yc3B9!$&n{!$\0$!%5~'!#6HF:SQ9|!#Uw%!'kS[5bO2SB:!}=+B:!uo$!'kXC!y$D7{O2SB;!'O]-O2SB<eQ!s&'!x~,mQ@p!x~4!'Nu$!x~%B8Q!wBa!'o:B!vp&<!vp\:?!v_&:>!v_dB;!'O2-O2SB=eQ!s&'!vT,nQ@oQ!$2~1!$TE$8cQ@xQ@yQ!$2_~VQ7BQ!$Xl'!sSBG!$2TY@{Q@Z!z[%@[Q!$2+^A0!$@|%!$07&B>eQ!s&':d!vs%O2!'QJ5kTSB?!s{&@~!$8;%@hQ@vO3SB@O3SBAeSBBQBAQ6=Q6A!$83$BCQB@O2SBDQ1KQBCg03lZSBEQ1}g03maSBFQ7pQ6PQ2RQ2xQ32!s/7ZQ2x!$2h&SBGQ2RQ1?Q;YO1Q8wQ;YQ7~!#I&$!s<2!+0J'BH!sD58=!sZ1!sJ8L!s~78O!#IP$!s<&!$4R0SBIg03o4SBJQ2IQ;[Q<RQ3hQ!$69OZQ!$694[!$69$Z!$691[!$691[!$69:O2Q@bO5SBKO7Q!wx%LdQBLg040@SBMp,2fxQ1}Q!wY%BGQB!u5'@bp+06_!u7N[!u76!/\,$6[!u72\!u72\!u7;SBNQ7Z!$8K$Q2!-R4%6]Q2Kg041KSBOQ7|Q7OO1SB!yf$;YQ7`!$7<%!s4$;O!s='y!sF-l!sF+7!'eB$!sT'W!s=-o!sK0p!sK,!t8';Q!s/&8L!sO,7b!sO+8!tJ'81Q7{!&[%$BQ!sQ-e!sQ,A!sz'V!s/'U!s/'R!sX-j!tb/7k!s40!uK07!uK-S!s=-!uK07!uK-T!s=-r!sK0s!s4,{!sT'M!s/'NQ2Z!{y%3!s$aSBRQ2Rg042TSBSg043ZSBT!&ho%2qQB!'G+%BSQBT!+lc,zg044`Q62!~<%7!#Gu+1O2!'E%$BS!%u}%BUQ2iQ8NO1SB!w-$<IQ!&sM'!&s<'!&s''!&rr'!&ra'!&rP'<PQ!&rY12!/<D$2Q;_O1O1SB!'GR%!sJ0!#['%!sB8k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=86S!s=87a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9!wd97!wd97!wd97!wd97!wd97!wd97!wd97r!s=9s!s=9t!s=9u!s=9v!s=%!&zi2!s$cSBX!t9$YQ<Z!s/']!s/&8E!s/'D!s/'I!sA3<hQ2ZQ<!#4'%SBY!t%/!sx$!$Y=$<YO2SB[Q!&uO$!sq%8E!u^%!s=0D!s=&ZQB[!s{'\QB!'Us&@eQ;!sq$]Q2U!s4%Q@mQ8!'T|%!s=0lQ8L!s=6k!#@0'!sB5jQ8=!s=6i!sY>hQ7~!u#&]!#?z2^O9SB_Q:k!#CI%6=Q2Sg045hSB`Q6A!'l6$2SBaQ2UQ!s9,Q!s[$O4SBbO2Q1KQBag0471SBc!#>i+6P!#>l%!#A%4BN!#?]'dQ!'mE&8QBbO3dQ6Qg0482SBeQ16f0O1Q16f1O!'i:'6f2O1f1f0O!&IF&?jf3f2O2!s/%!+M{$Bf!#Y^-Q?jf2f1!sI%!$Zw$!sc%6f3O1f!&h8%1000SBgQBf!sB&4O1!t$$!sB&g048!0A2&3f0n20!$`L&12!s-%0i392b2pB0139i3:2b1!s2$:pB012oSBhQ!uM4BgpB1139!s+$:pB1!sO$if0Q1<Q2JQ1TQ2IO1SBj!$np&IO!%:z&?j!sK%!uO$Q1<QBjO2O3d!$rb%ISBk!8AD$f3f2Q8]QBCQB@!s+$!#I,&!$Tv$`!$TvS\Q!#CR4!676$6\!#CR1]O!#CR0!s6$!$TvDBlf0O3i3;1l!vc$;SBmf1QBE!yz7dO7f0O6ON!,9r+1gg0494SBnQBlg04:9SBoQB_O1SBp!yU%gQ2wQ!$g2$2yf0g04;=SBqg04<EQ;[g04=MO2SBrQBpO2O2Q3!yr$!$I{$=Q!6gu$O2SBt!'nk%!68V%SB!&{]-3!tY%>PSBv!$fC%^QBlQB_O4!,;S:!6<W%6!6<W$SBw!,;V'!'f4&!uJ$?TSBx!uJ&yO2O1g04@VSBzQBl!se$g04A]SB{!sJ&|O!4UJ$O4!#ac&!,73$!vT/QBn!y+&a!y+T]!y+6!-@~$6]!y+2^!y+2^!y+J}Q!x+0!wS+!wJ+!-@d%SB~!wJ2Q!wE+_QB}!wE@!-D`%6!-D`$SC0!wE5}Q!w8%QBzQB!s|'!v~9!,AFX!6=l%6!6=l$SC1!,AI,7P!,?U%SC2!,?X^!6=k/6!6=P$6!6=k5!sA+O3SC!,OAH!6=n<6!6=na6f!}'$C4!#7?&!xP%O!'>%+C!,?N&!-@E9!{M1c!{MT_!{M6!0#O$6_!{M2`!{M2`!{MIC6!{MC!0#5%SC7!{M<aQC6!{M@!0'1%6!0'1$SC8!{M4C6!{M-C6!sS%!{M4!vm0d!vmT`!sH&C!vY1a!vY2a!vYJ9QBp!z;'!vY/1L!#>]$QC4O3SC:!vV<bQC9!vV5!}7-1!v<'9!v</9!sb%!v<2!~[Y!6Dk%6!6Dk$SC;Q!~Ga!6DV/6!6D;$6!6DV5!sA+O3SC<!~GH!6DY<6!6DYa6j!~G%=!~G=>!~G@!zR+f!zRTb!~A6c!v:%b!~A2c!zf2c!zfJ?QBpf3!zf86!%'\$!u{$!0'U%SC@!zo<e!u]&g!u]Tc!u]6!0-H$6c!u]2d!u]2d!u]JA!#41?!01;%6!01;$SCB!|s+!+#%&CA!|s/A!sS%!|s3!va57!~I%=O3SCC!vX<f!vX&h!vXTd!sH&C!'Jp0e!vD2e!vDJD!#3w5;!v&+5!v&'D!v&/!tV$f!v&1!#3uX!6M+%6!6M+$SCE!#3ua!6Lo/6!6LT$6!6Lo5!sA+O3SCF!#3uG!6Lr<6!6Lra6!6Lr?SCG!#3r?!z=29!}x-!-NU%SCH!zF<i!zF&k!zFTg!}x6!02w$6g!}x2h!zZ2h!zZJI!}x@!05j%6!05j$SCJ!zt+!+1/&CI!zt/I!sS%!zt1!v&/j!v&&l!v&T!s1&QCF!un0i!un2i!unJK!}J6E!uT+9!uT'K!uT/K!u8%!uT-!}HX7!6Rp%6!6Rp$SCL!}Hb!6R[/6!6R@$6!6R[5!sA+O3SCM!}HH!6R^<7!6R^a7!6R^?SCN!#><@!yg'l!yg&n!ygTj!|k6!-R3$6j!|k2k!y{2k!y{JO!|k@!09j%6!09j$SCP!z=+!+:8&!uQ%o!uQTk!uQ6!09J$6k!uQ2l!uQ2l!uQJQ!|#/Q!u=%!|#0!|g/L!uP+=Q1T!#wX$CRg04B`SCSQCS!x0%!+zG5l!&k?/1g04CbSCTQ2kQ1Xg04D_SCUQ62QCM!$;513Q@=QCTQ2qQ2uO2SCVO3SC!/$q$O4SCX!%re+!ty>!wK'70!wKTl!sH&CM!w70m!w72m!w7JYQBP!w7+Y!vO%BUO3SCZ!w:7!#3u,!5>=%6!5>=$SC[!uY+>QCRQ!wG+o!wG7m!wG1Q!wB'Q!w=%!yx/!5=o$6m!-rW$!wQ4!wF$\!tz&!~T%ef0O1QCXQBhQ!#dE&7PQCR!#d=%7O!#d=17P!#d='CR!#d=/!#=4&M!sM$OQ!99O%<!sj$dO3QCRO3Q8]Q1=QCRQ1=!vL;!-Od%7!-Od1@f0!vH+71!vH7o!vHL7!-O:$6o!vH=!vE+012HSC]f1Q7Pf0O6!u,;2!u,&!#\%&^!u0+?!vq$!u1'0!u17n!xSMo!u1%n!xS?_!zO'!$6D$<2Q!+4-15GO!&HG/SC`Q;b!%bQ~!%bQ3<1Q<0O3SCaQ!&K8[!'c}-2X!&K9>!'cz,H!uq3!&=:&2Y!sk,SCc!ws&!#>OLp+074!{$$!x~$O<SCdg04Eg!shC!#4g$!0D=7p+075!t#,!yO372!,;9/Ceg04G>SCf!sB%!{b83!yW$72O3SCg!yZ/SC!u}$Cg!s9/!~s$!$<z&1!%]f?!xc@9~Q8aQ9}!$FHA!xS-!$P\'KQ1DQ:1Q:!+qO'!s+$!,=g$74p!,=g3!sY&Ce!vM,g04HXQCf!$Ne$!,=X%7!#@z$3!,'k%Q7HQ!-,7%!w5$6lO!,7P8!sa&!'#3$72g04Ij!t&&O2e!+kc%60QCi!+GY$Cj!u>,!%:z%!wV-!2%s$73O3SCk!wA/l!sd$!,=X3Cj!%:p$Ch!sF$g04K=!w{0O6!t:,C!'_p$!sV&63!ue$OHSCm!{@S5!#4n%4Q1TQCe!#4S'ChO2O3g04LNSCn!zd%C!5k^%g04MjSCo!s<'O2!zr&OQCiO1O4O3O<SCpg04OBp+076!t3&5!#5{573!{R/!#5{4Ck!#5g2SCqQ!ta%4!ta+Q!t\%4!t\+3!t\$l!t\%SCrQ2eQCV!{\/!#5`=!{Y@<1!$EA1!$DjChQ@YQ@ZO!$DZ>Q1hQ4TQ2eO2eSCsQ8]Q2]Q2qQ2]!#4v&e!&5f'SCt!si%!#I1$o!uKe!$G9$!+|GI!uK'[f0!uJD@M!tx&eQ3hQ1@QCVO2SCug04PdSCv!#Dv+wO6SCxO8SCy!{'J!7G}$!yq%6!#=x'CSQCq!s4,rO<SCz!z_%!6AND76O8SC{g04R4!#8-S!6h?+!79-+p+077!{Z45!#8-0|!#@c>!0At$75!#>X0SC}O2SC~!{8'!&Fh6!':#p!'9`D!'9AQ!&51&O!&IxcSD!&I`69nQ>fQ!'9,8!#3y-!$`M8!$t_7!s+$!&I]%SD1!'90&77!&,W$D!'93177p!$u%%mp+05I!#Co$!'93/!~G'k!~G,!yC36!yC0D3!~e+!#AN%!~`,!&Lf?!&PP~!&PP~!&PP'~!&PP$D4Q!&PP~!&PP$SD5!vk@!&PS6!'3L+!wv-!&PazSD6!'3Q,77O2SD7!&X}-!'3>,!zE,ep+04i!zO'6oO=!#7V21XQC|!&M]$D8!u-$!#7_'~O2SD9QCvQ2kQC}O2SD:O6!{#/g04SMSD;!7XYF!#5u$O8SD<Q!{:,!#AJ$og04TVQ!+hW$1DQ3OQ2V!sa%!$J\$RQ2T!sE+!|9$4:!s>4!6&,1!sC3E!sC?!5hK/!sC3!5\\/!sC3!5QQ/!sC3!5OB+jO4Q2[!#W>-SD=O3!wC%g04U!8co$4:QD=!s;%!$}O8!,BzrD!}II!&DQ%!#7i-!}7Z!#7[4:E!,hk5!#5Y/>O2!|PMf0QD2!#7;;6o!,OL8C|O2SD?eQD?!,OS~!,OS+!,O4J!#5U%!,Nsw!,Ni'D>!%1A+!w0Q7!w0OQD8Q:AO2SD@eQD@eO7O5QD;QD<!#43%3eQD9QD:O6!wJ9!#Qm3!%&#$8f1Q!';jG!%5c9e!'04G!&PD,!|:F!#:c$7DQ9dO3SDA!x-t!'S=$3O2Q=n!|O'f!&,N$DB!x5R42Q66!#7W$3kQ3jp+029!x7$!x21OESDC!9e0B!#Hp%7Q1TQC|O1QC~O3O8SDDg04W3!sE&8Q1TQD3!#`o@7!#G2$6!#^d4SDE!#OI'CsQCxO6SDF!tiFQDE!#JK&O8SDGg04XYSDH!#t-U!5\+%7!5\+$SDI!#t-`7!5[o/7!5[T$7!5[o5!sA+O!$>eG7!5[o<7!5[oa7!5[o?SDJ!#t':fHQDH!w0M!0\}%7!0\}$SDK!#el'J!$C-+!wA_!0\y/7!0\^$7!0\y5!sA+!wAJ!0\y<7!0\yY1LfL!$%n+7!0]#?SDL!wG3!}4&:!#h4'DM!wP,!wG=!/-n%7!/-n$SDN!wG+I!wG^!t[&;!t[,O!wX+!/-{/7!/-`$7!/-{5!sA+!wXJ;QDO!wY;=!wY\K!wY-!//&?SDP!wY'!#mc+9!#^f67!#^f@!uy/!2Wb$77O3SDQ!#6$4R!v~,SQ:m!xR;!2Z-%7!2Z-$SDT!xR+HQ7PQDS!xSZDM!sb$M!x/&N!u-5!xD&DQ!x0/SDUO4O2SDVO<SD!%u3$!#Zn@QDSO8SDX!x^0:QDMO3SDY!xa9!2ZK'SDZQ2_Q2aQ!9u=&!wf,@!wf7>!#Ez0[!wiA?!ua%>!#Zt1D\O2SD]O3SD^!wl'!9v[<!zR;SD_!uj$!u+$DS!%&f%2uO5SD`!#7_05!zc&!2\S5SDaO2SDbO2SDcO2SDdO2SDeO2SDff8Q:mQDWQDeg04Y3!xlS!#f>$8!#f>28!#f>'7Q!x]$3SDgQDVf3Q6=Q1CQDV!#zX%CQDVQDVO3e!s5'g!s5%O?!th$XQDdf0!s1$YQDcg04ZI!xp'!xu%2eQCVg04[W!s>'O!%TS&@DQ@E!#vX0!+tX1SDh!#ey2Ct!#Z-,SD!+{^&@HQ@I!#tY0!+wy3hQ@M!#tN$DjeSDkQCuQCwO6!yE$!&8~$e!'3#$jf0Q!#g2&QCuO1SDl!#3O$Q:2Q2]QCu!t]$!s['2O2SDmQ1jf2QC!&$}%012of0Q2q!t2&!sR'!&K['!&Vb$!&V[%!sd'@MO2SD!-Y+%!s;+!&VC$DoQ?rQDmQDn!sA,!&V#%DmO!&V#@f2!16s$!-O#$!&V+%!&TK,Do!'`zI!}B$2t!'|Z$!+Nb+u!#Fz0!&Tt<5Q!-[5%!+Q:+!s4$!+5{$!#Za2!+Q7/!0-l$!+Q7-!+Q4/!#z^1J!&y]M!&V#T!&TdD!&Se,!'>SP!#o~E!&S|OCa!%6A+9>!&SsS!#Lu4@\Q@]!'<$%!&BD$2!&T&$Dp!&S7+1XQDp!s=$O2!%KB$!#6L3!&SC/!s+$Ef0Q>WQ42f!8-7$fCp+05D!%\S/!'`O~!'`O,!s+$!/$]$qg04\cQ2\f1O2e!v/$!&Sb%QD;Q2\Q2eQDlO3eO9Q:mQD_QDb!#;;+!#;$,g04]kSDqQ1}QD^!#9h$!#5x$Q!s;$p+07@!s=&D[QD]f3!$,,/1!%[7'U!%Z-+!&/M%]Q9TO!%Y?4!{9,!-Z4B!yaB!#Wd$EQ<0O3!#tt0!{nB!#UU:HQ9;!sd/EO!&[KZhQ<5f0O2Q9n!+PY'!y};!%cS+f8f4p+056!&ZA/@SDr!#lU7!t;'!wL7!+[O/!wL,SDs!sP&DsQ!%]qB!%[_&2Q=a!%\],=_!+[%-!#YcD!#]l@AQ!+WP-!x$C!'L:S!#mvE!&0~%aO2SDtQ8fO3SDuQ!+#e-!'L}?!uUA!so%!+#b&O!'Oos!+%3B!uY%@1!&cf$Dv!uNJ>p!uNBv!uNT!t8:@2Q>r!sd-!yDF!#rab!+?P6B!'N|E!~7%1Xf0f1O2SDwf2O!'N9&5Q1hQ>Z!'Nb,6!s8&!'Nb18Q!'NL&9Q!'NA+?_!'M}$!t,$!',b$8!+?4g!s+$!#sG%!#`n$!#s-/1!'tL%2`f7O1f8f3p+04np+05!&sr$!#s/6f6Q2`f5!#K~$x!#s2$SD!&ZU&D0Q!#{g,@!+5q57@!#gE%56p+05Rp+078!#{dS?!#N50z!$/K+D{!#{g3QD5Q!#v70@!+&b$!#v46!tm'!u~/!tr%!#v46D[!#v4%|!#v4/D]O2SD}!#v4%!#OE$~!#v40!'Ue'f7Q2`f6!u3$E0QDz!xy%D{f7!#I0+!#<e2!#8H:!%oP+|!'_Q$E1!'_{:!%oq'!%qF&A]!%q='!#8}$E!s['E!sd5QQ!t$-!#9A+!#9E;=`!%oC35Q!%o\%1Q9`!#9@D!'`DV!#39%!&38,Dt!$E@$E3Q@?!&39'!#6EFE3!,&y'!#?R'!#5OD!tmFDt!#;FI!sr@E!#A<P!vlW!vf29FO3SE4!s-$Q!'?\L!sl%?~!+R$'E4!vlL!#KhV!&yp$!t3+!'BYG!&;>,!z5c!ue+!&B6$Al!-^>/E5!z@O5Q8i!z@4O!%rDhC!#3c6bQ1hQDwQ!%o+$4!#Ml$E6!&wQ$E!+6b+E!'aI$f!,21,f1f!#M~%!#NR%6!sd$!#;|'!$@+$Vf7!&i[$E!7z0$!-s4,5!%rW$E8!#;m&!&{d'8!&{d&!'9R%!+`+&!&8M%!#6W'6!'C;$X!%rd%cf9!#9+/E9!u6,9Q1e!&<8%!#<f>!#<rHt!#IQ2!#9N'!#<Y+2f3f4p+02A!#9X,<!#9X/!wD&xQD!+Vk%D|!to%eQD}QD~O6O=QDrQ!#<k'!#]W5V!#\c1!#]T'!#]@>!s[3Dje!#]2'!#^=-!to%E0Q!:[5&Ct!#:RA!#}P=!#8Q~!#8Q0?~!#8Q%:Q@?O3SE;!|Z&SE<!}=H:!#8WV!#4i\!u++9F!#:O+!$$9/!v6:!uEJ;!&u%'!#3\1!$$0S!xY0!#3B,Dp!%i-$!|}'Dp!#35/gQ=mf4!}p+DBQ!#3a-7Q5?!#3>$O!$$]G!},,!||-!#FM$6!|n9!z}'@M!|n'!{T&O=i3<3Ha3pB013<i3=3Ha!{D$3=i3>3Ha!%JT$>i3?3Hc0!s3$?i3@2v!s2%@i3A2w!s2%Ai3B2a!s2%BQ:mQD`QDag04_9QDR!':I%2qQ2uQ2u!$NZe@Q8a!$Q#OK!s]$ZQ@Z!$YQ&!$N^8!%LK%uO2QDhQDkO:!#ms$fBf1g04`df1Q2RQ2wQ!:ce'!:cW'2}Q!:bu&Q31Q6Qf0O5O2i3C2Hr!v9$!#NX$3!&3R&O4SE=!s1'i3D4HAF!&#A$Di3E4HAF!&D=$E!s:'F4HDI!sH%Fi3G4HDI!sH%G!s:'H3HB!s9%Hi3I3HB!sT%Ii3J3Hms!s3$J!ub$Ii3K4__rc!s:$K!tn$Ji3L4Hinv!s4$Lf1f0O2n211100001012!s/$0!#g8$Ii3M3Hf!uQ%M!sSEN2HR!sR$N!sRC!s+$6!sL'0!sL-127000i3O1e!u-$Oi3P5Hacc!uQ%Pi3Q4Hac!uK%Qi3R4Hsok!s4$Ri3S3Hfb!s3$Si3T3Hv!s3%Ti3U5Hpin!sk%Ui3V4Hsc!vf%Vi3W4Hsc!vg%Wi3X3Hbf!u>$Xf0O1Q3>Q7TO1!-Gx,!/VM&!-D~+!-E8'!-EJ'!-E\'!-En'!-F$'!/R?3!/Qv-6P!/Qv-E>Q!/Qv+E?O3SE@O3SEAO3SEBO3SECO3SEDO3SEEO3SEFO3SEGO3SEHQ!/Dv1EGQ!-~11EF!-N70>QEEQ!-o`1EDQ!-`e1ECQ!-_/1EBQ!-X\1EAQ!-OK1E@!-OK2E?Q!-Kn-!ua,f0Q3>Q:cO1!-KU2E>O4eQ!-KE:Q!-K@9EHO3O4SEIeQEIQ!-K;$!-K''E>Q:jO3SEJ!-Ie5EJO4SEKeQEKQ!-1X$!,^&$!,\#&Q<\Q<pQ!,N9-!+kC-!+UJ-!+=i-!+6C1?LQ!+5RR?WQ?}!#R{0!+4m4!#S_-!sT4R!s]6!+3];!++}ZQ?aQ!+#|1@6O4Q@8eQ@9eQ!']J&!'?-0Q!'=i%!%}h$!%}U&!%Z12!%}K:6PQ!%}K0ELQBIQ!%yq+EMdQEMQ!%yl3!sN%!%yl0!%xE;Q!%x@%QO1SENQBRQBUQBVQBXQBZQ!%f'$B^O9SEOQEJ!$-$%6=Q!%ck3!sF$O4SEPO!%ck%Q!%cf1!u6&!%cJ-EP!%cJ$Q!%_`9!%]X5!sl'!%]X6QBnQBlQBoQEOO1SEQ!%]N7QBqQBrQEQO2!%]:&ERQ!%\r3Q!%\m0EO!%#51!%\S7QBx!tJ&S!%$$&!%\I%QB{!s@&TO!%\DHB}Q!u80ERQ!%ZCB!ts4!%Z%8!tk-!sb&!tc:!%73M!%Yg0R!%Yg&EUO4Q!%V_JC6!uh4!%T^B!uh5!%TD7!uh,!%TD&!uh4!tR'9QEQ!%Rn,ERQ!%RZB!tR5!%RZ7!tR-!%RZ%!tR2!w4O;Q!vx%!%O8CC?QEQ!%MN,ERQ!%M1?CA!uF6!%K,7!uF-!%K,%!uF3!t@,!%Jq>CD!t@6!%IC7!t@-!%IC%!t@0!v^OE!v^&!%E|CERQ!%E_?CI!u46!%C[7!u4-!%C[%!u41!%C[0CK!s~6!%B,7!s~-!%B,%!s~-!v2OL!v2&!%>fKCO!tr6!%<b4CQ!tr/!%:x%!tr0!tT1!sf'!%:x$QO1SEVQ!%9^+EW!%9^JCYQEN!$BP$!%7x7!%7^/EVQ!%6J7EW!%6J/RQEV!%6J&QO!%6J1R!%6J'EV!%6J=QQ!%6J+!;K[$QEV!%6J'EVQ!%4L$R!%4L3!%420RQ!%2v+!%2M$CbQ!%/M&CdQCmQCpQCyQ!$vC&C{QDCQDDQDFQDGQ!$S0LDI!y1%!$Ol`!$OR0R!$K1+!$LJ5!$L:=!$Kx0!sm/!$H^+!$GD4!$G&0R!$G&,Dff8Q!#R>+pB213D!s+$E!s2-F!s+$G!s2-H!s+$I!s+$!#Qa%!s2$!#QY%p!#QQGp!#QJGp!#QDg!tl$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wp!#PP'n10212H12301021113O1112o!ur$!/@7$!04;YV!#Eh%T!wZ$!#?/,!0B4$S!0B4gS!%O:/S!%<d$R!%O:5!sA'!$Q=H6U!%YY<W!%YYaX!$Q6>!#7L<ei3Y3CFq!x/$Yi3Z5C590!{@%Zi3[!s5$!x}%[i3\3AM7!xT$\i3]3AM6!s3$]!y_+0!z,9i3^3AM5!sS$^!sSE_3AM4!sS$_!sSE`3AM!#a#$`!{67!sS1a3AM!ur$3a!sSEb3A!;@{$3b!sSEc3AM!#ac$c!sS?!#]<$d2_H!sR$di3e3Cfc!s3$e!s_Ef3_H!t4%fi3g3Ha!#]@$g!tnC!t;%!~t?!t-%h2Q!v=%hi3i2Q!wx%i!wKEj3Q1!xz%j!#4%Bi3k3Q1!y\%k!sSEl3Q2!t$%l!sSEm3Q2!xz%m!sSEn3Q18!sS$n!sSEo2Q9!sR$o!xyEp2Q!s~%p!sREq2Q!yy%q!tREr3Q3!sS%r!sSEs3Q3!y@%s!tTEt3Q2!uU%t!zBEu3A0!#a~$ui3v3Wao!s3$vi3w4Wlb!#bO$wi3x3Ww!s3%xi3y3US8!s3$yi3z3L7!y}%zi3{4L14!~L%{!uME|3L4!v{%|!sSE}4L16!sT%}!sTE~4L17!z%%~!sTD404L18!u,$40!sTE14L15!ui$41!sTE24L16!s4$42!sTE34L12!sT%3!sTE44L12!v2$44!sTE54L13!v2$45!sTE64L19!u\%6!z3D473L4!u,%7!t%E83L6!w4%8!sSE94L11!tV%9!sTE:4L2!s4%4:!sTE;2L!sR%;!uXE<4L10!u+%<!t$E=3L8!w_%=!sSE>3L5!w^%>!sSE?2L!t#%?!sRE@3L8!uW%@!sSEA4L22!uW%A!sTEB4L20!tW%B!sTEC4L2!#9J$4C!sTED4L23!xa%D!sTEE4L2!z:&E!sTEF4L2!w3&F!sTEG3L9!sS%G!y8?2!sS$H2G!u'%Hi4I2G1!s2$I!s^+0!s^82i4J3_H!s_%Ji4K3SST!s3$K!zREL3SPB!sS$L!sSEM3_H!tb%M!sSCpB013f!sLHd!tGEN3SSS!tG$N!sSEO3RTC!sS$O!w8C!#K:W2!3Bv%2!3Bv82!3Bvg2!3Bv/2!&eT$2!3Bv5!sA+!#K:H2!3Bv<2!3Bva2!3BvYep!zw&P2A!|8%P!{X?!xS%Q2A5!sR$Q!sRCp!zn10!zn~!zn+R2A!|6%R!sRES2A!#4%$S!zlyB!zl&@!zl9?!zlX!9A#2?!zl0!$u>$2>!zl6!sA'!zl;!9A#1A!zl=C!zlbD!#S$Z4T3HHIpB214Ti4U3Hfl!s3$Ui4V3HKF!s3$Vi4W3HIN!xH$Wi4X4HOU!#7<$X!{DEY5Hstrm!sU$Y!yYEZ3H!#7k%Z!sSE[3HHD!sS$[!sSE\3HPV!sS$\!sSE]2HW!sR$]!sRE^2H!#7w$^!sRE_3Hsp!sS$_!|1Ci4`2H!#8K$`i4a4HGR!vd%ai4b2MF!s2$!#TmD4c3_H!#4:$c!sSEd3_H!#4;$!~yFe3_H!#AY$e!sSC!y>Ef3_H3!ss$f!sSC!sL$J!syEg2Zs!sR$g!sxH!#>G~!#>G/2!t@'fi4h2MP!s2$h!w6Ei2M!z#%i!tRG!v@-1!ul~!ulL!u:%j3Hsc!tG$!#YE?!{g%k4El!0R~$4ki4l3Eh!s3%l!xjEm3Ew!sS%m!sS=i4n3HS!z4%ni4o3HRZ!s3$o!t/Ep2H!#4V$!#XY'10!u>;q3Hs!#>Y$qi4r3Hsn!s3$ri4s3Hfq!s3$si4t2H!v9%ti4u3P!'e@$4ui4v3P1!}L%vi4w3P!#Oh%wi4x3HRG!s3$xi4y4HSPL!s4$yi4z3HA!#3'$zi4{3HD!x^%{i4|1!t5%|i4}1Y!s1$}!uM$ni4~2m!#>,$~i504reg!vc$50o").
Qed.

Lemma SPLL_keepL : forall m M, SPLL m ->
  (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v) ->
  SPLL M.
Proof.
  intros m M HS Hk. unfold DSlA6a_1.SPLL in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply Hk; [assumption | lia | cbn; lia]).
Qed.

Definition lit_pcL (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrA.f_deflate_slow + 0x6d0)) : word)
  else ((waddr! (AddrA.f_deflate_slow + 0xd88)) : word).

(** * the literal arm, f + 0x598 -> the flush (f + 0x6d0) or the tail (f + 0xd98): litA then litB *)
Lemma lit_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> cell s6a_segs m (SP + 248) 8 ((S + 96) / 2 ^ 3) -> IREGSL regs ->
  1 <= ds_strstart X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * ds_lit_bufsize X -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M1 M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_slow + 0x598)) : word) m s6a_rom)
           (mkst R (lit_pcL X) M s6a_rom)
    /\ DI M1 M (DeflSlow6_3_free.slit1 X) /\ AF M /\ agree_out [(sp - 368, 368)] m1 M1
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp ->
          a + Z.of_nat w <= SP + 248 \/ SP + 256 <= a -> cell s6a_segs M a w v)
    /\ cell s6a_segs M (SP + 248) 8 (S / 2 ^ 3)
    /\ HREGSL R /\ getr R 6 = zw ((S + 172) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw ((S + 96) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r [6; 10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL H248 HRG Hs1 Hsn0 Hsn3 Hse Hwb Hfc.
  pose proof HDI as (_ & _ & (_ & _ & Elbs)). pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (litA_blkL regs m1 m X HDI HAF HSPL H248 HRG Hs1 Hsn0 Hsn3 Hwb)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & Hk1 & HR1 & P6 & P11 & P12 & P15 & P10 & Hfr1).
  pose proof (SPLL_keepL m M1 HSPL Hk1) as HSPL1.
  set (c := arr_get (ds_window X) (ds_strstart X - 1)) in *.
  assert (Hc : 0 <= c < 256) by (apply Hwb; lia).
  assert (Ecc : wrap8 c = c) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  destruct (litB_blkL R1 m1 M1 (slitA X) c HDI1 HAF1 HSPL1 HR1 P12 P15 P10 Hc ltac:(apply Hfc; lia)
              ltac:(cbn; lia) ltac:(cbn; lia))
    as (R2 & N1 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & Hk2 & C248 & Hfr2).
  exists R2, N1, M2.
  split; [unfold lit_pcL; replace (ds_sym_next X + 3) with (ds_sym_next (slitA X)) by reflexivity;
          replace (ds_sym_end X) with (ds_sym_end (slitA X)) by reflexivity;
          eapply mstepsF_trans; [exact Hms1 | exact Hms2] |].
  split; [replace (DeflSlow6_3_free.slit1 X) with
            (set_dyn_ltree_fc (slitA X) (arr_set (ds_dyn_ltree_fc (slitA X)) c
                                          (wrap16 (arr_get (ds_dyn_ltree_fc (slitA X)) c + 1))));
          [exact HDI2 | unfold DeflSlow6_3_free.slit1, slitA; cbv zeta; fold c; rewrite !Ecc; reflexivity] |].
  split; [exact HAF2|]. split; [exact Hag2|].
  split; [intros a0 w0 v0 Hc0 Ha1 Ha2 Ha3; apply Hk2; [apply Hk1; assumption | assumption | assumption | exact Ha3] |].
  split; [exact C248|].
  unfold DSlA6a_1.HREGSL in HR1 |- *.
  rewrite !Hfr2 by reflexivity.
  split; [exact HR1|]. split; [exact P6|]. split; [exact P11|].
  intros r Hr. rewrite Hfr2 by (eapply reg_in_sub; [| exact Hr]; reflexivity). apply Hfr1. exact Hr.
Qed.

End Walk.
End FXG.
