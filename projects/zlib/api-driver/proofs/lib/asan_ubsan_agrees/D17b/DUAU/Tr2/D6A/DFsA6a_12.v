(*              (                            ,                           ):              the 11-15 image's decimal literals -> the AU image by name (meanings in the           ) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (               ,                                     ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the          notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (        the Both/ layer): deflate_fast on the both image, the loop's flush (f + 0xc3c -> the _tr_flush_block call; its return site f + 0xcd8 -> the flush_pending call), made by                        from the ASan text D6A/DFsA6a_12.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.108551-      ): the cut points; THE BOTH CODE CALLS flush_pending (<11-15 pc>, a0 = strm, ret f + 0xd0c) where the ASan code inlined it and called _tr_flush_bits: fbr_blk is a new statement (          's        of          ); the registers (the entry needs HREGSL and the two cells the both head stores: fb_blk takes HSPL2 for the ASan text's two register premises; block_start's shadow address goes to s0 and strstart's to s5 across the first call; S comes from the cell SP + 152); UBSan's checks (window not null, no wrap, the signed subtraction strstart - block_start), closed from the lemma's own bounds and the contract's ZRH6a fact 0 < window. No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_12 () := KReplay.lz_vm "#%_gC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y4SPLL!t#w5HSPL2!t$w6HREGSL!{p25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!~O>Z01C!|Kx;ds_strstart!tj>!sB=3pow!u/@2!sa=opp!uLy>ds_block_!uO%9!t3Z2E17BitsLib2BR!yHn6Segs6a8s6a_segs!#4bxFd!wB=mul!wB}lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!#5472eq!#>@-!~f60!wx~_!z$$!t-x<ds_hash!t1$!uq:x00I!#3iZ4LibA5ExecF7mstepsF00C8!uA[PropExec4mkstK!#C;C!#DP,!uH-4True01!#5Ft7s6a_rom!uVfgetr!#7~^:SymEx2Expr2zw!sp\3D6S@DeflSlow6_6_free7fb_bufp!s|q6fb_len!#7y<ad!#8>=div!#Ho;4bool00!vm_9!vm%Tac6reg_inK!t;<list!#K<-!sF81K!t{A2!#=jf6BR_ou!#>]_8DSLayout;dsl_scalars!swh:dsl_arrays!#50k9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#JR7notK!#S]B2!vDf5cell!xyi8p!#Ax%!u/<3na!~_?!sE$!#L]l6ZIface7arr_len!s~xge!#3Kh6p!#DL$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#@?m<DeflBlkApi6a:zsl_outA!#X7o!#L=+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!#@[<sub!tDx<region_facts!z[h6zp_ou!#Y5<6of_natC!#83;length!#LJx:cs_out_!#QG{<cs_avail!#BEc!vn'5zp_in!t|y8cs!#3Ns!yr,5dsh_K!t%x9dsh_flush!#fax6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#E'd!|-'8z!#Ey&!#iUmRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#L975proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk1C!#bZ?7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!#T|e!wI$!|yr7A_SHGOT!s}wVAR!#8KrSHB!#HB;4lxor!#zR?3!xRn7TrApi6a6ubt_S8!#E2xUBT_!#f{<6modulo!#@9_!#h],1!#h]$wf_wsz!s{ulbs!s{q5wf_ao!w?x8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;e2Peano2lt!siB5mkrelI!#^t?!$,534Znat5Nat2Z6inj_lt!#rO72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'I!#t7<!$/[<:pow!tgJdiv!tg1I!sW5:ZM!w@,!t8$!y>$!$:9=!#nk$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#t-A1!sxA=!sx0C!xo<4fin!#ey_:FillWinMem5apar!#\8,5Lists7ListDef3nth!xk=prod!#xO]!#6u'!#aP%_free:zr_!#T0%K!tGA!$#Pn!#c#0zrh_W!t+n4DS6a@ds6a!$8n/!t/r;!t/$!$3N%!t&r=!t&$!$=I'!#<Wi!x`%8bs!#di$!#5f?2!#5HE8!sJF5!#3gD6!sIE7!#42H3!spE!#w-_!$,e,6szwrap!#tWr6wrap32!x`rle!#jL$!t|x64!t|q=!uy%_range'!#WM76eq_in!#Gq<4land!s`88!s`%_r!sb=ones!sD<9land_!sI$!#Ohd<cell_read_at!$6+d3rdn!$#nC1!$WC:?!s<26BvBase=bytes_le_to_Z!v6<8ltb_spec!#:\;8BoolSpec!#DX=3ltbK!#;a96Forall02I!w?_!}w%8sidecond!$5e`!st+c_deno!#pJ_!$6Y+3mkE!#sp;3app!t5i6NoVa!$+|`!ss,2F!$9Ni3F0'K!xOo5K!#8>h4expr02!stp3!stp1!stp:!wLp1K!$dA?5Instr;branch_!sX$2!sXT!vlq<!stp=!stp4!|zi=symex!#9v$le!#AqD3!#BcH1!#<'<mod_small!#Y<A9and_morph!sOB6eq_if!$<E88!#Zh$f!t;C6mkapp2!sLB3in!#\,68ZifyInst7Inj_Z_Z!#[fD!#7ha!$LA-ed!#^nn!#el$Sym6sh0_rd!#ITE3!#Jb?3!shF!#IsE4!$T?8or!#XW7!#[e:2!z|D5Psatz!t`8!sO82!tLN!{{=7div_mo!#FK<=mod_pos_boun!sMBneg!sM25!ze%PreOmega1Z;div_0_r_ext!sL>mod!sL'!u]N3!vZK4!xe>3Pol!#\dE!sp&5!sOK7!zLF7!zLE5!zL85False00!#4879!sC$_indC>!}em!$nM&23FXG4Walk9sub_sx64L!#GkB1!#Fue9scs!#Fvn=!tj%_of_rev!#ix73and!u2a!t=,7pins_okI!#=0n0!#8$jvv!u\i8vb_go!#I^k8f!sup7rg!su$!#O9e6!#cK$!$%S]!sr5!|4g7flat_ok!#O8<s!#h&`!u&'sok!t5@fs!}^j8!w{&!xr]!$j+,6acc_in!#5n~lk3FRf!t{g3!$>H^!sn-<rng_acc_litZ!uq~alk4FRsd!v|~!v|%!~m`7!yp%F7accs_ok!srg8run_acc!$78o!%,0'dfsCA!|[i;entry!%4C$!uog<symexF!#ut%!#3]d9sym!%61%1!#7Lfs!uf$!$vH]!ti8!#`Tf3run!$zy=N00!$;3@;bv_unsigned!sPA5bv_eq!#9Rfreg!|@c!w_+_reg!#=mjchang!$kU`!st-sr_pi!$o%`!u\&5sr_i!#<\ginv!w?i4s_pc!snf9mem!#H\d!vF+_log!{+A4BvWf!$3n9x01!#q4;tra!x:h6s!$kXc!yz,:!$zm$_sub!#bVS!#h0p;!tNT!#fvp8!$O><!%=:<6ltb_ge!sFAltC3!yg%7tactics<f_equal_hel!%=zy?set!$+3~9!$'/&!$oLm!#>K$!#wMQZ_to_le_byt!#z]=7add_0_r!#lKo3!#BCv9sh_apartS!v$K>!|/$!sE+8store!#7Ka!#3$+>!#jK$!s{'!#[K2!$Ce%e!$B{Ee!#gIA7!$Dt%!|\=to_nat!#RGf!#Bm%1!$#c[7CatExec6w!z7%!$HMvADI_s!}|{!$^v,9AF_!u=&!v,cD!$r/$_!}L1!ww_!$+`$;sub_frang!suhA!su-_later!s{f@!s{/her!%ISx7DI_eqs!%2[f@cell_write_other".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in constr:(HIS : rng RNG a b).
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
(*         the window from the name (          's item 3): 320 + 128 + 4608 = 5056 on both *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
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

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(*         the frame's range is stated from the names (FRf); this closer wants its numbers *)
Local Ltac acc_frame :=
  let H := fresh "FRfv" in pose proof FRf as H;
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H; acc_by H.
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
      | _ => let F := hisN in acc_div F
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_frame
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
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac dfl_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx := run_genF_open pins fuel dirs rds vbx pvx F0.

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
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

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
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DFAST_FR6a; lia | lia]|].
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
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 320, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  (* both: DFsA6a_1.SPLL's 23 cells, in its order *)
  pose proof HSPL as (L80 & L152 & L184 & L128 & L56 & L72 & L24 & L168 & L144 & L16 & L8 & L160 & L136 & L112
                      & L120 & L48 & L64 & L200 & L208 & L104 & L96 & L88 & L40);
  unfold cell in L80, L152, L184, L128, L56, L72, L24, L168, L144, L16, L8, L160, L136, L112, L120, L48, L64, L200, L208, L104, L96, L88, L40;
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


Local Abbreviation FRMSL := (DFsA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DFsA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DFsA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DFsA6a_1.fp_towerL S p zp).
Local Abbreviation IREGSL := (DFsA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DFsA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DFsA6a_1.FREGSL S sp).
Local Abbreviation TREGSL := (DFsA6a_1.TREGSL S sp).
Local Abbreviation CREGSL := (DFsA6a_1.CREGSL S sp).
Local Abbreviation MREGSL := (DFsA6a_1.MREGSL S sp).
Local Abbreviation HSPL2 := (DFsA6a_1.HSPL2 S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DFsA6a_1.FRMSL in F;
  destruct F as (F312 & F304 & F296 & F288 & F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DFsA6a_1.SPLL in K;
  destruct K as (K96 & K136 & K128 & K208 & K112 & K120 & K40 & K32 & K24 & K104 & K0 & K8 & K192 & K200
                 & K16 & K144 & K176 & K168 & K160 & K152 & K184 & K88 & K80 & K72 & K64 & K56 & K48).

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
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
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
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DFsA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DFsA6a_1.SPLL; repeat split; frame_cells|];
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

(* the loop-flush entry's registers (the both HREGSL) as pins *)
Definition BPINSF : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)].

(*       , the both image: the reads up to the call when block_start < 0 (       <11-15 pc>      , 7 first reads):
   &block_start (the cell SP + 72) and its shadow byte; block_start (var 35); strstart's shadow offset (SP + 192)
   and that byte; strstart (var 36); S (SP + 152) *)
Definition FBRDNL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat)].

(*       , the both image: the reads when 0 <= block_start (       <11-15 pc>      , 12 first reads): &block_start and
   its shadow byte; block_start (var 35); &window's shadow offset (SP + 176) and that byte; &window (SP + 184); W
   (var 36); the 32-bit mask (SP + 24); strstart's shadow offset (SP + 192) and that byte; strstart (var 37); S *)
Definition FBRDPL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 152)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 4294967295); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat)].

(*       , the both image: UBSan's checks (window is not null, window + offset does not wrap, the signed
   subtraction strstart - block_start does not overflow) leave side goals behind a run; they close from the
   lemma's own bounds and the contract's ZRH6a fact 0 < window (HL) *)
Lemma sub_sx64L : forall a bs, - 2 ^ 63 <= a - bs < 2 ^ 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 64 (a - bs mod 2 ^ 64) = a - bs.
Proof.
  intros a bs H. transitivity (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 64 (a - bs)).
  - apply szwrap_of_mod; [lia|]. rewrite Zminus_mod_idemp_r. reflexivity.
  - apply szwrap_small; lia.
Qed.
(* the signed-subtraction check compares (0 < block_start) with (strstart - block_start < strstart), each as 0 / 1 *)
Local Ltac ub_side :=
  solve [ assumption | lia | zcond_close
        | repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 64 (_ mod 2 ^ 64) = _ |- _ => rewrite H end;
          rewrite ?sub_sx64L by lia;
          repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
          first [reflexivity | exfalso; lia] ].

(** * f + 0xc3c: FLUSH_BLOCK_ONLY's arguments, to the _tr_flush_block call (<11-15 pc>, ret f + 0xcd8) *)
Lemma fb_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> HSPL2 m -> HREGSL regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X < 2 ^ 62 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xc3c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_6_free.fb_bufp p X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_6_free.fb_len X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xcd8)) : word)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 8; 10; 11; 12; 13; 14; 21]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_12 ()) [] "#<mhp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Dg008NS1Ef2f1f0O<g009mS1F!s]:Q1DQ1Ef2O8g00;HS1G!sO%5flush!sI$f3O4g00<aS1H!sC%2spf4O3g00>;S1I!s;,7!s;$?VS1Jg00@1S1Kg00@MS1Lg00@kS1Mf5O1O2g00BMS1NQ!s7%g00BiS1Og00CFS1P!vw/QQ1PQ11!s%-!s?&RO1S1SO1S1TO1S1UO2S1VO2O2Q1JQ!tG$CdS1WQ1OQ!sk&2Q!sQ%XO1S1YO2S1ZO1S1[g00DAS1\f6O1O2Q1NQ!s2%Q1ZO2O2f6Q!wIH!vj&9f8f7O<Q!uz$EfS1]g00FmS1^!tS'!s%21!s/-!s%5!sA+!um&_O1S1`O1S1aO1!s$/S1b!s71!s;%c!tD:!s{%bO1S1d!s\5e!tz=!sT6fg00HH!v5=O6S1g!vZ1g00I`S1hg00J=S1i!sV$O1!tE$!|Z$jO2S1kf9f8O;!vj%KbS1l!wNM:f9g00M:S1mf8!yz$NZS1n!s2&P8S1o!s2&QVS1pf8O1O?!t8%S4S1qg00SNS1rg00SlS1sf8O1Q1s!tw&O3!y}$qQ!sG$ULS1t!sG%t!sG-qQ1rQ1i!s?%!uY'O3O2O2!{j$VoS1uQ1>!s%$Jg00WIS1vQ1^p,3RNGg00XWS1wp,2fxf=g00Y^S1xQ1<!wd11!yQ=1!sG1!vx$yO1S1z!x$%{O1S1|!x@3!xJ/}g00ZAS1~O3S20f;g00Z]S21O5Q!th'0Q!tc3!tT8!sA/!s5/4O1S22O1S2!{I%24!t^=O1S25Q!t[%6f;Q21O5O4!wQ'=g00\7S27!ta&5!ta'!t1$!wL$!s`$9!wD$]>S2:p,1SO1O3S2;!sl+Q!sg122!s_+<O2S2=Q2:g00^HS2>p,1pf:O2!y#/!sf31`!sf+?O2S2@!sf%_^S2Af:!uL$!sb=1Q!~P$2B!sj+CO2Q2:Q1L!u,%D!sa<3!sY+EO2!wi7!#4&1!wZ/!y%?2F!s}&GO3S2H!tN<8O1S2I!sR&J!u+$g00a3S2Kg00aPS2LQ2Kp,1S!{51z!t8,MO2S2N!#7i,!#5^'2OO2S2PO2S2Q!#58<!s%;1!s%CTO1S2R!uu9S!s=7!sE,T!s,%UO2S2VO1S2WO3S2X!xP>2!vH$Y!wu+Z!xP%2KQ!v@71Q2Y!t<,[O2S2\Q!v$%]Q!tE%^O1S2_O3S2`Q16Q15O1S2aQ1qg00amS2bg00bMS2cf0g00cZS2dQ2aQ2EQ!s/&J!s/'9!s/'<!s/'?!s/'C!s/&!|w0RO1S2e!u@&!sP'Zg00d:S2fQ2aO1O3!s$1S2g!}E$dZS2hO3S2i!vF,2f1O2S2jQ27f?f1O2O3!#A[$i201rpB1120!#6L$!s$,i211RpB0121O2f0Q1]Q1^Q1cQ1eQ1fQ!#:#2Q1kf;f:O!~]%!#9VM=f<Q1mf;O1Q1n!s,%o!s,%pf;!#9B%!#8Q&s!s?%!#935Q1t!sB%!#9-6;!#9-6!tvS>f=Q1mf<!tv%!s,$o!s,%pf<!tv4<!tv><!tv;<!tv5Q!#:w,Q!#:r,!#9''AQ20f?Q!#9?126!s:&!#7{$!#7;/=!{{$!#6q$>!#6q3@!sD$Af>!|$$!s@$!#5r$!#4P$!}7%2`!zO$!yx+!yo$C!yo/!yj9!ye/!wAN@f?Q1mf>!wA%!s,$o!s,%p!tv$!wA1?!wA>?!wA;?!wA7!s{-@!s{>@!s{;@!s{3!x<DEQ20fC!x<6C!x<GB!x<<B!x<TG!x<Q!vF'B!vF>C!vF;C!vF5!s]-D!s];D!s]1!v{DIQ20fG!v{6G!v{GF!v{<F!v{TK!v{WtfF!v$;G!v$1g00e:!#7TCIfHf=!#Mw&fES2k!sY/f!#QF%1pfHO8!sK%gVS2lQ1^!sB%fH!vP$g00hfS2mfHO1!s5%jCS2n!sM'p!sM,kRS2o!tY+fI!vQ$g00l_S2p!sz%g00miS2q!vl&pfIg00o7S2rp,1pO1Q1kO3Q1=g010JS2s!uy$A!sw&0O1g010cS2tQ1@O1S2uO3O1S2vQ!sP'!w@$1Q!s?%!#;I&21x!wJ$!wH2!tP$!v21J!v2+I!v2$Q!v,%!s=$fI!yW&mfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{tDNQ20fL!{t6L!{tGK!{t<K!{tTP!{tP!wY2L!wY+K!wY/M!wY$L!wY+L!wY/M!sV$L!wY5M!wH+M!wY3M!wYAO!wYH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!yEDRQ20fP!yE6P!yEGO!yE<O!yETT!yEQ!w7$P!w7$O!w7+P!w7/Q!tq$P!w75Q!v~+Q!w73Q!w7AS!w7F!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!xfDVQ20fT!xf6T!xfGS!xf<S!xfTX!xfQmfS!vz/U!t^$T!vz5U!vi+U!vz3U!vzAW!vzD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!xEDZQ20fX!xE6X!xEGW!xE<W!xET\!xEQ!vn$X!tT&!vn4Y!v]+Y!vn3Y!vnA[!vnB!t61Z!s}+Z!t63Z!t6A\!t6>!w|D^Q20f\!w|6\!w|G[!w|<[!w|T`!w|Q!vY-\!vH+]!vY3]!vYA_!vY@!sh$^!sy3^!syA`!sy<!wRDbQ20f`!wR6`!wRG_!wR<_!wRTd!wRQpf`!vD3a!vDAc!vD>!sf$b!sfAd!sf:!w&DfQ20fd!w&6d!w&Gc!w&<c!w&Th!w&Sd!v1Ag!v1:fV!#XhOgffQ1mfeO1Q1n!s,%o!s,%pfe!#q?'11ES2wQ1^fgg012NS2x!ti'!#iV$g013\S2yg014;S2z!s8$4ZS2{Q1rQ1mff!#yd$162S2|!s:/O7!vQ$!t'+7JS2}!t''QQ2y!s%$!#p4$2~Q!sw&n!sc%Q!sr&n!sr98VS30!sr-!se+o!se1o!se-g019bS31!sj';3S32!sj%!v`&1SQ1p!sX$6!sV%<?S33!sV$!sH$!sD'4!sD%=NS34!sA23!sA%?1S35!wrMhfg!sg'<g01@MS36!sK$!vk&!u~&!uF&!sQ'5!yy/!|?DkQ20fi!|?6i!|?Gh!|?<h!|?Tm!|?Q!xc$iQ!zW3!yT'!xh'm!tX$!xh+!s5&!yO/jQ!z>0!z1-i!z11i!s`5!z+;!s`0o!s`/!z#%jQ!yz8i!yz&Q!yu%j!yZ+i!yu&Q34!s<2!w$$!ykOkfj!sb'<Q!yf-i!yf%!s,$!u$$!sL'!yf2!us'k!vU<j!vU1j!vU3k!vU<!s`0o!s`/!vU%k!vU9j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!};NoQ20fm!};6m!};Gl!};<l!};Tq!};Vm!xx<l!xx1l!xx3n!xx<m!xx1m!xx3n!xx9m!xx1n!xb+m!xx-!s<1!xxTofn!sb'!xx0m!xx%!s,$!u$$!sL'5!|M7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{iLsQ20fq!{i6q!{iGp!{i<p!{iTu!{iVq!x<<p!x<1p!x<3r!x<9q!x<1r!w~+q!x<-!s<1!x<Tsfr!sb'!x<0q!x<%!s,$o!s,%!sL%!x<-!u5's!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$o!s,%!sL%5!zIJwQ20fu!zI6u!zIGt!zI<t!zITy!zIP!wX%u!wX9t!wX1v!wB+u!wX-!s<1!wXTwfv!sb'!wX0u!wX%!s,$o!s,%!sL%5!ye-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0v!te%!s,$o!s,%!sL%5!y=H{Q20fy!y=6y!y=Gx!y=<x!y=T}!y=Q!w0$y!vr+x!w0-z!s<+y!w0W{fz!sb'!w00y!w0%!s,$o!s,%!sL%5!xm+4f{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$o!s,%!sL%5!xREp+01@Q20f}!xU6}!xUG|!xU<|!xUSp+01B!xXQ4f}!vs+|!vsV!uv$f~Q1pf}!vv3}!vv%!s,$o!s,%!sL%5!x@&!t5QA!w2%1pf~!t83~!t8%!s,$o!s,%!sL%5!x-GDQ20!vY$!x15!s=,!x4A!tn$!x7;!sC%!x:VF!x:Q!vmQC!uR%!u2'1!$'<%1AfS3!tL$CO1Q1J!sz&!s6+Q2og01CDS38!t1@!t#&BO1O8!w'$!si%!ux%!sA$Cg01D]S39!s\'O2S3:Q1DO!#]p2p+01E!#jj@!x{,!ty+n!s0+o!s0+!tG%!y/KH!y/&F!y/9F!y/JE!y/?E!y/WJ!y/M!sJ%f0Q!xC%E!xC2F!xC'Q!x>IE!x>'G!sd%!x>-FQ!x+=H!#opB!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#lg>!yd1G!yd+G!yd+G!yd+G!ydKL!yd&J!yd9J!ydJI!yd?I!ydWN!ydU!wu,I!wuRI!wu'K!uk$!wu/J!wu>L!#q^B!tNKJ!tN'L!tS$!tN/K!tN>M!#nm<!yC1K!yC+K!yC+K!yC+K!yCKP!yC&N!yC9N!yCJM!yC?M!yCWR!#4%U!wcLL!wc'N!tn%!wc-N!wc>P!#sRAp+01O!sf>Q!#sR:!xI1O!xI+O!xI+O!xI+O!xIKT!xI&R!xI9R!xIJQ!xI?Q!xIWV!xIW!tZ%!v{>T!v{IR!v{+R!v{+R!v{+RO1O5g01E:!#@rB!$oD'ra!#A#-,2HHO<!vK$JQ1KQ1D!sD$O2Q1K!sN&!$\w&2RO1S3;O2S3<O2S3=O2S3>!sa-Lp,1SO2S3?Q1K!$]}7!$_j11Q22O1S3@O1S3!#D8$!s$-S3BO2S3CQ!t=%DO2S3E!t='NQ1L!#o$'O2S3F!tB%!#o<,h!u-$s!uv$!sJ%GO2!ss&HO2S3I!u2/!#e`'!uq$!sp$!#eq&!s^+O2S3J!s[0!#]R&!s[+!#]c+!tM%t!tM-K!sm-L!tJ1r!tJ3!#zn,!s[,M!tJ12!tJ3!s7&!w:02e!vj%N!s,%O!su-P!su/g01F\S3Q!yJ$!s{/!s8'Q2Kg01GhS3Rg01HHS3SQ1rg01HhQ!z%$!u]$!u_$TO1S3Ug01JI!sA/S3VO2S3WO2S3X!tT+Y!tQ/KlS3Z!tQ-N!tQ$!s8'!#aR$g01M7!tA3[O2S3\!s{+]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3d!#N'%>Q3d!#4MFY!#4M%W!#4M8W!#4MIV!#4M>V!#4MV[!#L|P!uf%JQ3EQ3c!uoG]!uo&[!uo9[!uoJZ!uo?Z!uoW_!uoQ!uf%JQ3IQ3b!uoGa!uo&_!uo9_!uoJ^!uo?^!uoWc!uoQ!uf%JQ3JQ3a!uoGe!uo&c!uo9c!uoJb!uo?b!uoWg!uoQ!uf%JQ3LQ3`!uoGi!uo&g!uo9g!uoJf!uo?f!uoWk!uoQ!uf%JQ3MQ3_!uoGm!uo&k!uo9k!uoJj!uo?j!uoWo!uoQ!uf%JQ3PQ3^!uoF21!uo&o!uo9o!uoJn!uo?n!uoV23!uoQ!uf%JQ3YQ3]!uoG5!uo%23!uo8!s=&!uoD22!uo>22!uoW7!uoQYQ3]g01NV!#G#dKQ1LQ1E!#A1$1EQ1DO2O2g01P1!t'i!sN'O2S3eQ1K!s6'Q1P!%'6$3fO2S3g!tC$QP!tC]A!tC'g01RmS3hQ3:!#II611Q!#HK$iO1S3jO2S3kO2S3l!tP$TG!tPT2K!%$#528O1S3mO1S3nO1S3oO1S3p!#D@$q!sY-;O1S3rO1S3s!%$mByO1S3t!si%uO1S3vO!#JX/wO2O2S3xQ3q!v-,g01UjS3yQ!#e1&3xO2S3z!s-&{!|N$yp,1Sg01WBS3|O2S3}!s=%!#Jw+3GO2S3~!s='!#JD-S40!s=&!#I~'3KO2S41!sT'!#IN-S42!sT'!#I0%g01XLS43O2S44!s?$!#HL'3WO2S45O2S46O2S47O2S48O2S49O2S4:O2S4;!#FQ%{Q4;!~bG=!~b&;!~b9;!~bJ:!~b?:!~bW?!~bQ!uf%JQ3}Q4:!uoGA!uo&?!uo9?!uoJ>!uo?>!uoW!$}-P!uf&JQ3~Q49!uoGE!uo&C!uo9C!uoJB!uo?B!uoW!$zaP!uf&JQ40Q48!uoGI!uo&G!uo9G!uoJF!uo?F!uoW!$yUP!uf&JQ41Q47!uoGM!uo&K!uo9K!uoJJ!uo?J!uoWO!uoQ!uf%JQ42Q46!uoGQ!uo&O!uo9O!uoJN!uo?N!uoWS!uoQ!uf%JQ44Q4!#dvF2U!uo&S!uo9S!uoJR!uo?R!uoWW!uoQ4Q45!t:$Q!%T9<!#=x$+02U!%%-%1YZS4<p+02VO!%$q$1[8S4=Q1^!s;$p,1SQ3|!uu%!s=,!#=t/!sB4}!sB=!#=~-!s^4!#>',!s^4!#`:&43!sB%1r!s%$!#_W,f1O2S4>!#_n$!%=m%4?Q3XO2S4@!#d1$f2O2S4Ag01\LS4B!t,&[f4f3O4!w/%S4C!w8+000i234len'!wF$3i242P!s2%4!vL%]_S4D!tu,!#A`&qO2S4EQ39!w9%O2S4FO!sY&_6S4G!w9,!uA-Z!uA0HQ1KQ4?Q3\O2S4IQ!tg1!t_%!tY/`YS4J!we5!z4$!s?+!$`G0!s?,!#Ap/3!#gW%3[O2S4K!sK&W!#b8,3[!zW'!zQ3!s$,!}3GZ!}3&X!}39X!}3JW!}3?W!}3W!$qqP!|Q%X!x>%!zu+Y!|L9Y!|L>Y!|L>Y!|L>Y!|L>Y!|L;4>Q4@Q4AQ!{p+^!{p1L!z/>Q!{]+YQ4EQ!{E&Q!{@%Y!{@/4HQ4IQ!ssBJ!v853!s?0!zw9Y!zw3!zl+Z!zlT!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$1M!x$HZ!x$5Z!x$6M!x$EZ!x$;Z!x$;Z!x$<[!x$P!#3lF^!#3l%\!#3l8\!#3lI[!#3l>[!#3lV!$yaP!y-+\!z]9]!z]>]!z]>]!z]>]!z]>]!z]Mb!z]1N!z]H]!z]5]!z]6N!z]E]!z];]!z];]!z]<^!z]R!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg1O!wgH^!wg5^!wg6O!wgE^!wg;^!wg;^!wg<_!wgN!#3DFb!#3D%`!#3D8`!#3DI_!#3D>_!#3DVd!#3DX`!zD>a!zD>a!zD>a!zD>a!zDMf!zD1P!zDHa!zD5a!zD6P!zDEa!zD;a!zD;a!zD<b!zDP!vM-b!wI>b!wI>b!wI>b!wIMg!wI1Q!wIHb!wI5b!wI6Q!wIEb!wI;b!wI;b!wI<c!wIL!~eGf!~e&d!~e9d!~eJc!~e?c!~eWh!~eYd!y~>e!y~>e!y~>e!y~Mj!y~1R!y~He!y~5e!y~6R!y~Ee!y~;e!y~;e!y~<f!y~N!vK-f!w'>f!w'>f!w'Mk!w'1S!w'Hf!w'5f!w'6S!w'Ef!w';f!w';f!w'<g!w'J!~%Gj!~%&h!~%9h!~%Jg!~%?g!~%Wl!~%Yh!y`>i!y`>i!y`Mn!y`1T!y`Hi!y`5i!y`6T!y`Ei!y`;i!y`;i!y`<j!y`L!vI-j!ve>j!veMo!ve1U!veHj!ve5j!ve6U!veEj!ve;j!ve;j!ve<k!veH!}EGn!}E&l!}E9l!}EJk!}E?k!}EV30!}EYl!yB>m!yBL32!yB1V!yBHm!yB5m!yB6V!yBEm!yB;m!yB;m!yB<n!yBJ!vG-n!vGM3!vG1W!vGHn!vG5n!vG6W!vGEn!vG;n!vG;n!vG<o!vGF!|aF32!|a%30!|a8!s=&!|aEo!|a?o!|aW4!|aX30!x|M6!x|1X!x|G31!x|431!x|6X!x|D31!x|:31!x|:31!x|;32!x|Fg01b4!#38&g01cUg01d0!s8'!|d$g01eI!s83f^!s\-giQ2dg01iFS4Yg01jPg01kZQ1<g01l@O2O1Q2fQ4YO1O!wF%g01mT!sw%1g01o4!s2&!td%fIO3!uZ$g020SS4Z!t:,21[S4[!%R]&!s%/~O1S4\O1S4]O1S4^O1S4_O1S4`O1S4ag0232S4bO5Q!sv,Q4bQ!sA$4IS4c!$}i&!sF+3Q4[Q4aQ!s\13!s\%Q4cO!#~aF37!|\&5!|\95!|\I34!|\>34!|\W9!|\Q!uv'5!v486!v4-!vD%!&Sq5!v,$!|5&!s_'8Q2KQ4EQ1PQ3oO1S4dO2S4eQ4a!$B`'5!sW82MO2S4f!sO$1S!sK:!$@%'!$c9$S4gO1S4hO2S4iQ4a!$d#7!yG$jO1S4kO1S4lO1S4mO2S4n!t3:3sO2S4o!sv4!&I_$S4pO2S4q!tp=3NO1O2S4r!sh44l!sh%!t/$t!sh>uO1S4uO2S4v!sk$N!sR=!uQ%wO2S4xQ4a!$E1%!s%P!&DQ@!s$%S4y!wZC12!&Cq,O2S4z!wY81Q!&MO$!sL'{!u~>vO1S4|O2S4}!sr-!s8%~!t^>9O1S50O2S51!v2'RO1S52!z;;IO2S53!t2$O!t^>pO1S54O2S55!t^%Q2LQ4{!&FN$56!&FN$57!vHF11!&K8$5!s'$9!v,+5:!t#-~!t#&;!t#&<!zp;OO2S5=!w5:12Q2BO1S5>!w=-5?!tsGSO1S5@O1S5!|~%5BO2S5C!#6d$5\S5DQ5?g026:S5E!&LZ$2S5F!zl>k!sI%G!}d;!$n\${O!z;/2S5H!t|>;O1S5!x/$JQ4aQ5DQ5HQ!t]-K!u`G!&]4'S5LO2S5M!vk;!to$4gO1S5N!tr1O!t6F!wJ%S5P!s['Q!v#;2Q!t-3R!t-=!sv$2S5S!st=11!u+$!sy1T!sy:4mO2S5U!st-!xh%V!tQ=24O1S5WO2S5X!s^-!zY%Y!#9R-!|_/n!tV%Z!~</dO2S5[!%_h0!s$A!#=NF<!#=N%:!#=N8:!#=NI9!#=N>!}}%!#=NQ>!#=NX:Q!#<D>;Q!#<9:;Q!#;q$!#;E3;Q!#;:$!#:y3;Q!#:i$!#:P3;Q!#:=9;Q!#:&$!#9&3;Q!#8c$!#8C3;Q!#80$!#7|3;Q!#7i$!#7a3;Q!#7V9;Q!#7C$!#7,3;Q!#6[$!#6E3;Q!#6:$!#5j3;Q5C!s?$F!s?5G!s?$H!s?5!#43$K!s?5M!s?$!t}6!~b$!~=4;Q!~,%!}[4;Q!}P%!}D4;Q!}1%!|}1;Q!|m%!|aS!t#-<!yd<<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd;<!yd8<!ydV!#7EF@!#7E%>!#7E8>!#7EI=!#7E>=!#7EVB!#7EX>!|A<?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A;?!|A8?!|AX!s}-@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH;@!yH8@!yHT!#6aF!%[Z%3!%[Z83!%[ZI3!%[Z>3!%[ZV3F!#6aXB!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{};C!{}8C!{}V!s{-D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,;D!y,8D!y,R!#6&F!%dU%3!%dU83!%dUI3!%dU>3!%dUV3J!#6&XF!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b;G!{b8G!{bT!sy-H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj;H!xj8H!xjP!#5LF!%l=%3!%l=83!%l=I3!%l=>3!%l=V3N!#5LXJ!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G;K!{G8K!{GR!sw-L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO;L!xO8L!xON!#4nF!%sh%3!%sh83!%shI3!%sh>3!%shV3R!#4nXN!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+;O!{+8O!{+P!su-P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x4;P!x48P!x4L!#48F!%{W%3!%{W83!%{WI3!%{W>3!%{WV3V!#48XR!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi;S!zi8S!ziN!ss-T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq;T!wq8T!wqJ!#3ZFX!#3Z%V!#3Z8V!#3ZIU!#3Z>U!#3ZVZ!#3ZXV!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN;W!zN8W!zNL!sq-X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV;X!wV8X!wVH!~|G\!~|&Z!~|9Z!~|JY!~|?Y!~|W^!~|YZ!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z3;[!z38[!z3J!so-\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;;\!w;8\!w;F!~FG`!~F&^!~F9^!~FJ]!~F?]!~FWb!~FY^!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp;_!yp8_!ypH!sm-`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx;`!vx8`!vxD!}hGd!}h&b!}h9b!}hJa!}h?a!}hWf!}hYb!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU;c!yU8c!yUF!sk-d!v];d!v];d!v];d!v];d!v];d!v];d!v];d!v];d!v];d!v];d!v]8d!v]B!}2Gh!}2&f!}29f!}2Je!}2?e!}2Wj!}2Yf!y:;g!y:;g!y:;g!y:;g!y:;g!y:;g!y:;g!y:;g!y:;g!y:;g!y:8g!y:D!si-h!vB;h!vB;h!vB;h!vB;h!vB;h!vB;h!vB;h!vB;h!vB;h!vB8h!vB@!|TGl!|T&j!|T9j!|TJi!|T?i!|TWn!|TYj!xw;k!xw;k!xw;k!xw;k!xw;k!xw;k!xw;k!xw;k!xw;k!xw8k!xwB!sg-l!v#;l!v#;l!v#;l!v#;l!v#;l!v#;l!v#;l!v#;l!v#8l!v#>!{vF40!{v&n!{v9n!{vJm!{v?m!{vV42!{vYn!x\;o!x\;o!x\;o!x\;o!x\;o!x\;o!x\;o!x\;o!x\8o!x\@!se,40!ud:40!ud:40!ud:40!ud:40!ud:40!ud:40!ud:40!ud740!ud<!{@G4!{@%42!{@8!s=&!{@D41!{@>41!{@W6!{@X42!xA;3!xA;3!xA;3!xA;3!xA;3!xA;3!xA;3!xA83!xA>!sc-4!uI;4!uI;4!uI;4!uI;4!uI;4!uI;4!uI84!uI:!zbG8!zb&6!zb96!zbJ5!zb?5!zbW:!zbY6!w~;7!w~;7!w~;7!w~;7!w~;7!w~;7!w~87!w~<!sa-8!u-;8!u-;8!u-;8!u-;8!u-;8!u-88!u-8!z+G!%1n%4!%1n84!%1nI4!%1n>4!%1nV4!%1nX4:!wc;!%,8:4!%,8:4!%,8:4!%,8:4!%,874!%,88!s_0!%$?:4!%$?:4!%$?:4!%$?:4!%$?74!%$?6!yNG!%#w%4!%#w84!%#wI4!%#w>4!%#wV4!%#wX4>!wH;!${F:4!${F:4!${F:4!${F74!${F6!s]0!$vN:4!$vN:4!$vN:4!$vN74!$vN4!xpG!$v-%4!$v-84!$v-I4!$v->4!$v-V4!$v-X4B!w,;!$qV:4!$qV:4!$qV74!$qV4!s[0!$l^:4!$l^:4!$l^74!$l^2!x:G!$l>%4!$l>84!$l>I4!$l>>4!$l>V4!$l>X4F!vj;!$gf:4!$gf74!$gf2!sY0!$bn:4!$bn74!$bn0!w\G!$bN%4!$bN84!$bNI4!$bN>4!$bNV4!$bNX4J!vO;!$]v74!$]v0!sW0!$X~74!$X~-!v~G!$X^%4!$X^84!$X^I4!$X^>4!$X^V4!$X^X4N!v48!$T--g026Xp!&bP%g0282p!&{NR!&yp'HO<O!+f;%g029MS5!&LZ$!%[3$]Q1LO3g029m!sp&3HWF!x5%1!&|9,3rO1O1S5^O1S5_!'Ek-!sM$!s5'!%Su3!%Tq$!'8r$!sg$`!s,%a!%RP$bO2g02;B!tJ;3O!+h9-!,7L$!,3<+OQ1QQ!%]w$cO2!sq$<W!sq8LQ3V!se%3V!'#c,:O1S5dO2S5e!sf&=k!w0^Q2z!+99&g02?IS5fg02@4S5g!sA-!u=&L!uW'O2S5hg02@LS5ig02A1S5jQ1rQ5gQ3RQ1Ng02APS5kQ2zQ1Lg02B2S5lQ1rQ1LO2S5m!+:V'!vQ'!sD&!t-,nO<g02BLQ3TO1S5o!v3'UO2S5pg02C1S5q!y--rQ!'Lr$1L!s7&s!s4&5]O2S5t!{Z+000S5ug02CbS5vQ1QQ2OO2S5w!u['QO2S5x!sr'O!ut+!%`b$y!so1z!'/&&!s\${g02DJS5|g02DfS5}!t,%f1O3pB0000i252Ha!|r$5S5~Q5{Q5|!t9'PO2S60!}S-5S61Q!tr%3;O2S62Q!tg+3;!tg+3<O2!td063!t#&!tO%3;!tO,!tI&64!tI0!sh0!sF$5!tF&!z'$66!tF,!s7%7!tI&5eO2S68!tL19!tL05d!tL5:!tL0!sk%;!tO1<!uo'jO2S6=!uo-j!uo,k!uo3>!uo1j!tI5?!uo1k!uo3@!tF&1YO2S6A!tF,1Y!{n,Z!tF3B!tF01Y!tF5C!tF0!sh0!sF$D!w7'0O2S6E!w7-0!tF+5c!tF3F!w110!tF5G!w11c!tF3H!uf'UO2S6I!uf-U!uf,V!tF3J!uf1U!tF5K!uf1V!tF3Lg02EJS6M!%jM'6N!sS&4~O2S6OQ60!u+';!tN3PQ6M!%l/'6Q!s_'{O2S6R!s_-6!s_3SQ2fg02F;S6TO1g02FgS6UQ!s3&GGS6VQ1r!s3%eS6W!s3'HCS6Xg02HgS6Y!s;'IRS6Zg02J1S6[Q6[g02JQS6\g02K1S6]!#:`$K\S6^!#5S'6_g02L?S6`Q!s<&!#5K'6aO4g02LfS6bO7g02MFQ!t;&Q6\O2S6cg02Mhf0f2Q5lQ2bg02NZS6!}I$eQ1q!s9%O:f0f2O2Q6dO3dg02Of!tM%f1O3O4S6fi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5hf0i297__arith!s<$9i2:8__sat209!s8$:i2;!s8&10!s8$;i2<!s8'1!s8$<i2=!s8'2!s8$=i2>!s8'3!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$Ai2B!s8'7!s8$Bi2C!s8'8!s8$Ci2D!s8'!u&%Di2E!s8&2!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K4cstr!s4$KO4Q5fQ5g!+O'+yQ4aO1S6g!}0&!#?6&P!'<l$6hO2S6iQ5iQ!#<^0Q5k!#<@4nQ6gQ6h!#<I%6hO2O<Q5oQ5pQ5rQ5uQ5wQ5zQ5~Q61Q62Q63Q64Q65Q66Q69Q6:Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6NQ6PQ6QQ!|w$!|e$Q!|m&Q!|h&Q!|c&Q6X!{D,ZQ!|O$Q6\Q!|E$Q6aQ!|0+!u2$4Q6bO7Q6cQ6!zu&!s+$!xX%8Q6if!x,%!zI&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$KO4O@g02PEg02QRS6jg02QnS6k!&39$O2S6lQ2zg02RNQ3x!#B|$2sp!#C%0O6S6mg02SgS6n!&3s%1LQ1LO4S6oO4Q6jQ6l!xP+6mQ6oO4O2!#K1$!,X=,p+04!+qf%!#Ht'V!%ry&pO2S6pQ4aQ2LQ4n!#69%q!#IH-!sR+sO2S6!&%>$]!#LaH!&}[%4!&}[84!&}[I4!&}[>4!&}[V4\!#LaXXQ!vJ%!v?1YQ!v4,g02TG!xC$!#HG+!xI4p,2HLO8Q3F!wb$Q!,\u,p+04]!ua0!t~$^!,F$%6h!,H5$6s!,H5%\O1S6t!sW=1PQ3tO1S6u!s_&v!,Hn&!%xW$!vy$S6w!sh@1zO1S6x!sh&y!sh&UO1S6z!tIAmO1S6{!s_&|!s_%5YO1S6}!s_@23O1S6~!s_%70!u&03s!u&$71!u&AaO1S72!sh&3!ul14!sh%4!sh@5>O1S7!,T_%76!sh0!#P-+1Q58!#O}'77!t#%8!tiA1!&'I$79O1S7:!t/&;!v<&VO1S7!#RJ&!sd4Q!sT&=!sT%4EO1S7>!,H,&!s$'!}RG!$Wa%4!$Wa84!$WaI4!$Wa>4!$WaV4!$WaP!vD/`Q!{~$!{v7aQ!{`$!{O7aQ!{9$!{17aQ!zs$!zk7aQ!zU$!zD7aQ!z-$!yu7aQ!y_$!y77aQ!xq$!xi4aQ!x[$!xS7!sg1b!uY=b!uY=b!uY=b!uY=b!uY=b!uY=b!uY:b!uY9!{+G!$T}%4!$T}84!$T}I4!$T}>4!$T}V4f!{+\d!x6=e!x6=e!x6=e!x6=e!x6=e!x6=e!x6:e!x6;!se1f!u<=f!u<=f!u<=f!u<=f!u<=f!u<:f!u<7!zJG!$R=%4!$R=84!$R=I4!$R=>4!$R=V4j!zJ\h!wq=i!wq=i!wq=i!wq=i!wq=i!wq:i!wq9!sc1j!tw=j!tw=j!tw=j!tw=j!tw:j!tw5!yhG!$OQ%4!$OQ84!$OQI4!$OQ>4!$OQV4n!yh\l!wT=m!wT=m!wT=m!wT=m!wT:m!wT7!sa1n!tZ=n!tZ=n!tZ=n!tZ:n!tZ3!y-F5!$La%4!$La84!$LaI4!$La>4!$LaV52!y-[50!w7<51!w7<51!w7<51!w7951!w75!s_12!t==2!t==2!t=:2!t=1!xLG!$Im%5!$Im85!$ImI5!$Im>51!xLW6!xL\4!vr=5!vr=5!vr:5!vr3!s]16!sx=6!sx:6!sx/!wjG!$Fu%5!$Fu85!$FuI5!$Fu>5!$FuV5:!wj\8!vU=9!vU:9!vU1!s[1:!s[::!s[,!w0G!$Cy%5!$Cy85!$CyI5!$Cy>5!$CyV5>!w0\<!v8:=!v8,g02Ue!sR$!#}S'+05;p+04_!#\j,5<Q2NQ4aQ1\!sF$!+Jd$2WF!su$!sa/<p+04`!sa/=Q4nQ4!'@$+!s`$Xb!uQ$!s`/=p+04a!s`/>Q2\Q4]Q1M!sF$!sa&Z@!tT&>O1!#gy%6MQ!,}v&7!#|v'\O2S7@!#qE+2]!#qE17A!#hH/!#h`-!#hr$!#hZGM!#cU'7B!#rh&nO2S7C!tI,6q!tI3!#i;H1r!#i>2g02[WS7EQ1rf1O2S7FQ!#s,+\5S7G!#iM6g02\YS7H!#ii8!#j$=g02]=S7I!s1&`S7JQ1r!#sB&QO2S7KQ10Q1XO1O3S7LO2S7Mg02^CS7Ng02^jS7O!sS$3O2S7P!#jh'!#kE>7PQ6`Q7L!sS&O7Q2tQ6[O1Q!u9VQ!u4$Q!u/%!t|%2R!t|%!u6$RQ7NQ!tgQQ!tg+O8!#m&:i2L4__x1!}Q$L!ux$!$0&$[f!#|A$f0!-A1%!s?'WQ3<O1S7Sf!$-r$f1!+Kd%!~X-Lf0!{c&SO1p+05LO!#rr$!#n7~!#n7,i2M!#s\&!ud%Mi2N!s8'!up%N!s+$K!#7N+rg02_MS7TQ5IQ5\!}s-!$3X%IO2S7UO2S7VO2!sE,!#6C+rQ5\Q7VQ5eO2g02`[S7W!sN-!sP'!|y$!sj%NQ7VQ7U!#5v&!so,!tT2?O1!sM$S7X!tI+?!tI5X!tI$Q!tD+?!tD4X!tD&X!tD+!#9jF!$JK%5!$JK85!$JKI5!$JK>5!$JKV5F!#9jS!vy4A!vy&!vv+A!vv4!sR+B!wM+Y!w02B!w04!$//%7Y!w0-!sz7C!sz+Z!sz2C!sz4Z!sz&Z!u$+!x&E!$J;%5!$J;85!$J;I5!$J;>5!$J;V5J!x&V!vW/E!vW&!vT2E!vT3!sW+F!w0+[!vf&[!vf&g02b2!#=U%GO1!sV&G!$='$!u+%:Q39!sH-!s{+G!yU+O1Q2:g02cIS7\!sT1!sv-!tl%g02d`!s=&HO!'/g&!xS%W!s>/S7]!tz&]Q!$?t'f<!v&3I!uQ+^!$87$7_Q1r!#5,'fXS7`!sT,J!sT+aQ4yO2f0O3i2O1z!w6$Og02g6S7b!|;$!sn,f0Q5\Q7a!tV%3!sR%!$%o%7_O2Q7`Q7^g02gTQ5dO1!ty$h2Q7^Q5d!#A7%7?Q7A!#@P6!$&8Q7BQ7DQ5q!uJ,W!uJ+c!y#%!vl&cO2Q6;!xy,!sW+Y!sW+d!vx&!#A0-!$8v&IO2S7e!$8v,IO!$7V&!sc%f!#Af0g!$8y0I!$7Y37h!$7Y/!sk%i!{k-5S7jQ5q!tt&Z!{K'!sU%!s;+O2Q7i!{G3\!uI+!$=I1!$,`~!$,`%_Q7N!#BN%5d!$,`E7!$,`~!$,`9M!s+$Ni2P!#>I&!$4_$Pi2Q!s8'!t^%Qi2R!s8&3!tv%Ri2S!s8'!$4_$S!s+$KO3O6!}k,I!}k%lf3O6!#9f&`Q7^!|v$Q7l!~Y$hU!#JW%K!#Kt/J!#3^-J!#?^'1hQ2IQ3R!$4e$7mO2S7nO2S7oO2S7pf>!}:'pO2O8Q1uQ6U!-3A$7qQ7q!#7X&?Q7qO1S7rg02ieS7s!tR&LQ2:Q2NO1Q4!$;`$jkS7tQ7qf0O2S7u!#NR%rg02kMS7vf0!tu/K!#5U&3O2i2T2bs!{N$T!~[$lJS7w!sO-1L!s=%lS7x!|S$!s@0!{I0K!#3F%mPS7y!sO2O3Q!s:+L!sc'2bQ!s{/M!s{7M!#7w$!#;zDS!#;z%Q!#;z8Q!#;z@bQ1rf2Q1LQ!+qm-!y9+!'$l%n010!s#$20000!#<J6!#9<-P!#9<'P!#9<+!#<^PU!#<^M1!vh,N!x#,mmS7zg02nNS7{g02o\S7|!y]&Pg030hS7}p+05Rg0322S7~Q1rQ2dQ1r!$PR$dQ1rQ4E!s9'!+U{%!s=%!yi+O!#4t&80!sA&!uy%O!'AP$1rO1O3S8!-PJ'g032OS82!s0$3\S83g034eS84O4S85O3S86g035oS87g037=S88!'AK6!s%X6gO1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QQ4uQ4ag038KS8RQ88Q!sD%Sg039YS8TQ2!{[$S8UO4S8VQ2dQ7{Q!v#$:gS8WQ8U!$TH$8XQ2U!uK$zO1Q8T!-\B$4S8Y!sZ%g03<5S8ZQ2hg03=CS8[!sL'!sT/\!t0+Q8SQ2MQ4aQ!w5+!u'%]O1S8^O1S8_O4S8`!sX'ZQ6dg03>5S8ag03>gS8bQ5IQ8_O2S8c!t4/d!t4-QQ4s!t4$WQ8RQ8SQ8TQ2[!uk%e!uR&fO4S8g!s[-f!uc:h!sJ'!u>2[Q4]!u>&!u1%iO1S8jO4S8k!u6,2hQ8[g03@5S8l!v<,cO2S8mQ8lQ!uG$g03ACS8nQ8j!uR&oO2Q8jO2S8pO4S8q!uT0!vb&SO4S8rQ2fQ7{!{g%sO3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|g03BQS8}!}e'!&<''Q2Np+022Q!#Cw$2N!#Cw'Q2Nf0!#Co&S8~!#CJ~!~X$]!~X'90!#FD$91!#7f%90O2S9!#CP9_!s]+3!#CP5S94Q7eQ7gQ7hQ!#B9-`!s]+5!#8t/`!#B<9b!sV+6O2S97!t318!#^gYQ!#^X+!#]xA3CeS99Q!#Z}%^!sr$MO2S9:O3S9;g03DHS9<Q9;!#B[A!#[1,!xU%Kf0!sq&=Q9=O3!#Za&p,1SO!#@{$!#C,GS9!s/%!#C0k!s+$P!s+$Q!s+$R!s+$!#BX%Q5\Q2NQ7oO2S9?g03DoS9@!s9%Q5f!#Mi+2NO2S9AQ1N!sV,BO2S9CQ1JQ!s?+!#BM-2IO2S9DO2S9EO2S9FO2S9Gg03ERS9HQ9AQ9B!s+$Fg03F;S9I!s4$AQ5lp-0Q9AO2O3Q5iQ!$K/%NQ1rf!#Iz$!#J^$r!xB%FaQ1Nf1f0O2O1i2U1y!sJ$U!sP%S9J!}X%!#Ci%2NO2Q7oQ9Eg03G?S9K!t-'!s%/O!t:0!s19!#cr$r!s~%g03GeS9L!td+HHS9MQ1O!tg&4O2i2V1m!sc$Vi2W1n!s1$WS9N!vQ$Q!$h%&QO2S9OQ7nQ9DQ!tl9h!tlFh!tl/Q!tg'Q9MQ1h!tb,!t]%!tX'P!w}%!vH'!x-$QQ7mQ2Ig03HlS9R!$U#%!s%%3RQ3R!tO:5j!sm&3Rf0O1!t9&2S9SQ4aQ2IQ9QO<OBOBS9TO<O6S9U!#5sw91Q!#4l195Q!#3q=!#Qk$!zu%V!#Qk+9D!#Qk'9E!#5t2W!#Qh/9D!#Qh39X!#Qh/!sh0!sF$Y!#59M!#lf8!#jNW!#Q%$!#j0'S9Z!sVA!#6:13!~`$[O3S9\!so$!#jL&S9]O7S9^!#l;_!tk%!#71'S9_!tkB;Q6`!#lk,<O3S9`!#l-E!wk$!#k~-Lf0O2S9aQ!+YU$0!u_&b!,=w$9cO2S9d!#5r,Kf1!#8K%eO2S9fQ1NQ9e!#]j%!xW-!#8^%p+04@O2S9g!tN$!#TmSS9!$c_$!#8fwi2X!#TR&!#n,$Xi2Y!s8'!$ay$Y!s+$KO4O3O6!#S5$!#S,-7rQ!#Rx'QQ2:Q2Kg03IQS9iQ!#LJ$SQ!#LEXP!#>}'j!#LE/P!#LE/9k!#LE&Q82O3Q83Q84O4S9lQ8QO2S9mQ4uO2!#T\%Q!#TM+Q!#TH%9iQ9lQ8!#TA%!y4$TO2eQ!#Ng+Q85Q8VO4eQ7zQ7{Q86Q8YQ8{g03J[S9n!sN'!$Us$B!#DN%d!#57~!#57K!#3o,p-0!#3ro9Zg03L7S9o!sE7f3O6S9pO7S9q!~w+9Z!}NCi2Z4__p!#v\$ZS9r!u+&1JQ9af1O2S9!$|0%!s3%t!}#/!s+$ZS9uf0Q3D!}3'>O!{/%!#BpIv!s/$!#Bp~!#Bp,S9w!y=~!y=X!#c]c6`Q9[!#cUB!${p%BO2!#c]NS9x!s/$!wd~!wd1y!wd1!$z1$PQ5AO1S9zO2S9{!#>t,z!#>t'!#G@$!sH%|!#?#2}!#?#0z!#?#4!%&`0!sh0125S:0!#P\n!#Ok%S:!#PJ'3!#lq:a!#79&:2!#PG6:3!#PG8!#Oo':4!#PG/b!#PG9d!sV+5O2S:6!t,'!#PP%S:!#5FJ!s%%Q!#F>$!$0?33L[S:9Q1rQ!s+%!{O&f2!s6&!$0[$2O2S::f2!sE'O4O4S:;f!|#+O4!#6?Ag03M9S:<!#6[O!#6S84O6S:=!#APA\!#mp+2!vd$>!$0>+!t=Q5O6S:?!t=G!$0T-3iO1O3S:@!#Bl+!$1_,!#FNm!%$7'2!s%O!'t=Q!%;p$!s$_S:AO2S:BQ7Ng03M]S:C!vK$O!wh$8O2S:D!#H;%!#H8%qO2S:E!s:1sO2!s1'wO2O3O3S:FO3S:G!#GY&:H!x6;6O6S:I!wL-!x@R!$'i$!x='8!#=[D[4__x!#B'$[!#=a$i2\4__p!s:%\i2]4__p!#^i$]!}`2g03N@S:JQ1Jf2Q1KQ9b!{/$O2Q1Jf3!s8&3kO!$+S+KQ:AQ39f2Q3xO2O2f5!#o0$2Kf2Q3BO2Q!#7,2!#>p,[!#>v$!s+$\!s+$]f0Q3lQ1KQ3hp!,bi$:KQ3?!$vI&Sp+03\p+03dO!up%!#:]H:L!s/$!#:]~!#:]+X!s+$!#I5%S:M!#?O~!#?OW!#EcA!$=hVP!#PS0:N!#PSF9\!#5v+!#PCHf0Q9=O2S:OQ1NQ9=Q9b!#;S%!#a=X:!x2%!#@e~!#@e,O:!#O'E!#M-&XO2!}3%!-Z4'!#M\>!#m/%2O3S:Q!#Md=Y!#Md0\Q8zQ5m!sy&9i!sJ$!sr'S:RQ:RO3!sk4\O4eS:S!sn-`Q8yf4!uTN!~8$TQ2M!#P0E_!#P0A`!uJ1dQ8x!#Oi~!#OiY!#AF+!#AL%dQ6Tg03NZS:Ug03OFS:V!#7'$OoS:WQ1rQ4]O2S:XQ!s?$Q!s:%2~O2S:Y!s4'zO2S:ZO3S:[O3g03PXS:\O2!~?'O3S:]!~D+!#BS64!s<:!#Bc$4O2S:^O4S:_f4!#BW+S:`O4S:af1!#CI?3O2S:b!s_1c!#CN$d!#R[B!#3v@!#g<$!/Rv%2S:eQ6`Q6_!#Ll&!#A'v!#`S$!tG$5>O2S:f!#5D'gQ:IO7S:h!tGC!#6CB9<Q:e!s}+i!u>~!u>$22O2S:j!t?+k!#@V:7O6S:lO7S:m!#@YH!$NV$!wW+O8!s$%!#85@!#@E$i2^4__x!#@1$^i2_4__x4!s4$_!#@a$!#@Y$!|b61Nf!$+1$S:n!#bD+!{&$of5O2S:p!$=x%2f3O3S:q!sL,!sE$rf8O2S:sQ1Nf4!sp$!#@I1!#@U<^!s+$_!#@a-f0Q3DQ1N!#Mw+h!#Mw't!s-&uQ:t!%2w$!sG,TQ5IQ:tO2fIfQfV!#YB$:S:!#Xp$!$9>~!$9>9!s+$!#u4<1N!#91&cO2Q:R!#7J5d!#7J0gQ8wQ!#}y,!%;M&Q2]ff!#}v&!y_$!#xG%]!#}v+!#pF&]O2Q5\Q2]Q7oO2Q9@!s1%g03QDS:wQ2\Q2IO2!-'8&rQ2IQ1LO3S:xO1S:y!s<'\Q2K!#vJ&L!s\'S:z!t,&!s6'{!$3Y+g03QeS:|!t1+!#Vz$!sN%}!#i$+:{!sB%:{!sB$!yc'g03RLS:~!se/!tj%2S;0!se$!s7$!se%KQ:{!$8[$!se,S3S;1!se+:x!uA&:z!uW$!sM,YS;2!sM6{Q2\!sM'!s[$!s:$1rQ:!$:b&V!zf';3!v^,7U!v^%;4O1S;5!s<&!sW%WO1!ve&7UQ2L!s<-!#ke$Q7c!v^,S;6Q:|!sJ2S;7Q7!#{Q,!|B+X!sG+8!vJ%;8!#lb/S;9Q:~!sS4:Q1N!u%&2S;!$:Z$!s7$7d!vu%7d!vu0S;<Q;!$9q&!$GY';=Q;4!y@'!$El,!sD$!w4-S;>Q;2!sF2S;?!sd,!uF+[!sD+@!s8,!sn,A!t6,!sP,B!wF$k!wj%f!$,J%;C!wb,5e!wb&DO1!#59%!wW'5eQ2Lf1!#[~%Q5\!s2+!tC,EQ:|!s=&S;FQ68!wN/f!#\b$S;G!wF&G!#\r/S;HQ:~!sK+IQ1N!t]&!#P1$!s4$5\f!#^+%;J!wE%;J!wE2KQ;1!sK+LQ;D!w=+f4!$LW%!w5-MQ;2!s>&S;N!sT,5\f5!s<$f5!sS,OQ2L!s=&S;P!sM&6!s6&Q!vt%p!%fz';RQ!~|'!s;%!~},!sK-SO2Q5]!vc/TQ:|!sG-UQ!~j%5t!uz$]!~b0S;VQ:~!sT-WQ!~Y/5]!vC%!%n]$!s\-XQ;1!s\-Y!~4,;S!v>0ZQ;2!sO-[!sO,5]p,1S!sP,\!sa$r!t:$r!$,d-fFO2S;]Q1NfF!$,b$;^O2S;_Q1JQ!s>'9EO2S;`O2S;aQ9HQ;]Q;^!s+$`Q9I!s/$]!$,A%;]!$,AA9JfFfF!#8-$fF!$+o&Q!$$H%;b!$mr&!#I4R!#I$,!#Hz:9VQ9WQ9XQ9Y!#Xc'!#?G6!#I1/T?S;cQ!#I+&TkS;d!s1%UT!vi$!+JZ';e!#H}%8:O2S;fO3S;g!#IL/6gO2S;h!s:04aO2S;iQ!s|$Q!sj+4_O2S;jO3S;!#w%%Q:U!tT+V5S;!$/P%V^S;m!t~$!xq$nQ:ZO3S;o!t308;O2S;p!tG1!x=$q!s:'YQ!sx$Q;n!#K;&!%q~&S;rO3S;sO3S;t!tZ'\O2O2S;u!vE%Q!v@'Q;f!tG19O2S;v!sC'!uZ';iO3S;wQ;j!/p6%;x!uU+Q!u2+!sU,pO3S;y!s=4qO3S;z!uL1!z{${Q!t}%|!t}0!tz4!tf+!wY';zQ;{!ta'}!ta7!x?';kQ!t+C!tu+vO3S;~!s='i!s/'q!sI-{O3S<0!xW2!tE-!vt';jQ!wJ3<1!tH&!s/+;cQ!u3Bq!u<,!s/%:X!vP%<2O3!uL:!wi9y!uM4zQ!sk<u!#Qg,<!sI&!sQ+!#Qu6!#Qk66Q:^O4f6!#P}+f6!sO':!s1+!sT,!#Q[$5O2S<4O!s$$f!t3=!sS%6O2S<5!t12!s2;!se&b!s=/O4O4S<6!#~9C!#o7:WGS<7!#O\U!#nT$IO2S<8Q9<!#NY,6S<9!#O;H:jQ9<!#j;$g03WkS<:Q1rQ<8!#T>,9!~v$<;O3!s;&4jO2S<<!#i<,S<=!#R7CG!#R7W6`Q<8!#UZ3!#UCb@O2S<!#r%&S<!#qMA<>!tU0!ug%@!ugZ!w`K!#no$:j!xV'[O2S<AO3S<B!wy+Q!wt,PO3Q<>O3S<C!w\+!tpC!#vE9!teGGQ:FO3S<DQ7NQ!#Vm'!uHJ9[O3S<E!sa$G!#gV+!#Y_^<<!{h0S<F!usZ!yq::k!tNB!uD%!yi,G!#xoS8O6S<H!t5H!#x\&S<IO7S<J!v[E!#{xg9O6S<K!tpBD!v#2L!v#T:O6S<M!t5H!v#,NO7O7S<O!#_FY!#x><;O6S<PO7S<Q!t&[!#_j;<O6S<R!#5/D!$DLB!#`%$!$BQ'S<SO7S<T!#`1&O8O8S<U!#`>L!#`6$!#`-$i2`4__x5!s4$`i2a4__x6!s4$a!#`J/B012]i2b4__p!#`j$bi2c4__p!sb%c!#HTD:xg03XNS<!,3?%S<W!#RX%3!#Nq'f6O2f4!#Nc,<XQ!#Z@,!#=e$YQ1Nf6!#N]0<ZQ!su'Q2Kf5!#6Q%[!t$,3O2f7O2S<!#YA,!s}$2KQ39f4!-9I$<]!s-&^!#{`,5!#{`$<]O2O!$|e$rf7Q1LO3!si$!tk'7!sW+7!$FY$<_!#|},;Q1KQ<_!#|}+!#}N$=!tQ,7!tI&`!s-&a!sd->!sd$a!#}c88!#}c&@!s?+1Lf:O2fB!s7/9O2Q1Nf9!#Z+/!s+AS<b!sA8!#dy<`!s+$a!#~h4!s+$b!s+$c!#e?$!#~w&Q3zO2S<c!#Wg%!s4%dQ:KfCfWfBp!%v0&fXfHf\f]p+01Zp+01^p+03op+043p+047p+04SODS<e!{\$!#eO~!#eO+KO4i2d2r!$IM$di2e2q!s2%ei2f3H!&,Q%fi2g3H!&,p%gi2h3H!&-7%hi2i3H!&-V%ii2j3H!&-u%ji2k2r!#{f$ki2l2q!s2%li2m3H!&/T%mi2n3H!&/s%ni2o3H!&0:%oi2p3H!&0Y%pi2q2H!v1%qi2r2r!s>%ri2s2q!s2%si2t2H!t~%ti2u2H!t}%ui2v2H!t|%vi2w2H!t{%wi2x2H!tz%!$>n$0i2y1q!s1$yi2z2H!tr%zi2{2H!tq%{i2|2H!tp%|i2}2H!tK%}i2~1!vw%~!$Lp$S<f!#z@GmQ4s!#z5EfO2S<g!#z8?g!#il0hQ8vQ!$K=5\!$K=$9wQ9yQ!$+^~!$+^~!$+^V!#Mo$PQ!#F%$h!#:0'i!#=fAh!$+l[!$g$$[O2S<jO2S<kQ1NQ<j!$+vb<l!s/$!$+v~!$+vS<g!$+n9!$+O?h!$+O3uQ!$'q/kQ8t!#qq-!%O7-OO1!s0,fA!#r#%!sB-!#r-&!$Ug'!$q,,<m!{_~!{_w!{HC9<!%KL-!z`?S<n!v:+f0!v2%1!s>$of0!vK&hO1!zQQ!&Ar$!$n`~!$n`1!xV-!%1E1]O1S<qO2S<rO2S<sO2S<tQ9@!sY-<s!$o//!s?+O2S<uQ1N!sQ0O2S<vO2S<wQ1JQ!sF3!tL/1!~D$xO2S<yO2S<zO2S<{Q9HQ<uQ<v!s+$zQ9I!s/$u!#hw%<u!#hwC!{W7!$m1&!u1,Q<sQ<yQ!$n{^!$n6'9OQ<rQ<x!$n'_!$mR'9QQ<qQ1jQ!$mBM9S!~H$!$mH&1jO2!$m2$O<O6S<|!${|xvQ1QQ!x0%}!$Ta+<xO!#|e&<y!#ER0S<~!$TV/<x!$TV3=0!$TV/!sh0!sF$1Q:1Q!$Rt1:4Q:!#;vg!#OvO!#O4H!$Ij-1T!$Ij,S=2O7S=3!#PCh!t50:O1O3S=4!#^#,!#<vG9a!%Xz%VO2S=!&ih%9t!$13$!$WC1!%Xn%!|`$j!%Xn$dO!%XnMS=!tV%!$I/~!$I/9!$k>MQ:TQ!-70$Q4]!#EI>j!$@XAk!#=S0qQ8s!#<r&\!#<r32!%K}$y!$pW%!&OE+L!%<_0!sO,!$3_$!%<X/9j!#PL$!s7'!sn>!#>#'=7!tc&!sp+O!%=J'!#8@$=8!tu8!sJ&!,?K$=9!u$E!yR+!thK:Q7w!t7,!t[&;!%Af&!s>0Q1K!vt/LO2!ts0O!$Gt%=<Q=9!%BR,!sF'Q!t&%=!sm,Q!sm&S=>!uq/f1!u-<S=?!v=,!vk+S!vk+S!t2%@!s?,O2S=A!u~>S=B!%@`%!tv'R!s[%CQ7wQ!sp3D!uK&!s>1!uH$!tX+=@O2Q=AO3S=E!tu0T!tu+T!s\%!s<'O2S=F!vP,!sW+U!sW+U!sK%G!s?,O2S=H!tG,UO1Q=GO2S=I!#EG&!ui&=?O3S=J!u[%!t%+V!t%+V!sr%K!s?,O2S=LQ5!%+6$}f0O1S=M!t9,VO1Q=KO2S=Ng03XkS=O!tA21LO3S=P!%8b~!u1$eO!$2L%=Q!$-X$=R!#:~%=QO2S=S!$gA8g!s]+T!#6|2!yy$U!$gA8!$?p'=V!#C9&!s>'!$gA7j!sV+W!t03X!$u[]!#wB%F!$fTM!#rXC6`!#t~&!1/v%2S=Y!#<>'Z!#n9_=Y!$FV/S=[!su+9p!#eHIZ!#d>&N!%%:&=\Q:nf3!#_;9Zf0Q<V!wN%60O1fMfQO!#Y\$!$D:~!$D:W!#:{%!|v$i301bn200213!#4T$021000011000i312b0pB21!%Vd$3!#Cc$~f0O1!#6S+R!#6S']Q=DQ=EQ!#3b'=HQ!~},L!~x&^f1Q=LQ!}{,!&y\+3S=_!}{x=RQ!|t2=VQ!{|P!|#<::!|#/S=`!|&`!$iu%PQ=YO3S=a!|8$!%3\'=b!|$C!{S-:=!#muOZ!#lq,NQ39f0f!}M$c!{e%dQ1Nf2!xW$f4!#h%?!{r3!#7l$!{|$IfQO!#bf$!{|~!{|eQ=NQ5m!#:+-e!|23100!#=n$p!|+8!sU81!sU2!#Cs2OO1Q80O2O2S=fg03YJS=g!sB-!#A+'!|10!&&ld!$^yi!$^|7!$3|+!$80%\O2S=!$7X'r!$;7$=i!$3t%!s[3;jQ:[!sB+!$4,&!$3v9!$]w2!s<13!$4$$!$^#,O4!}p1j!}pC!|k-!#}m:h!#z2Y!#;wB7NQ:D!#^#&:lO7S=k!t9w7MQ7NQ!#<z'Q<H!$$ZD!#RYD!tAAR!tA$a!#`U'!#=s?a!&+{3S=l!$]RN!s+$!#|:%!#5O%B!#{v+!{19:nQ:pQ1JQ:of7O2S=m!#_,&[f4O2!#wM$JQ:o!$]'%!1H|,Q7SQ39f5f6O2S=n!#YI$=n!&,|/S=o!#wY7!#w_B!$w=2!%dU'hO!1IY$Q3DQ!$]U6!#3Z$h!#78$p+04>p+05ap+05bO!#7/$!#7G~!#7GX3O6!#60%80O2S=pf=!%o='!$]r%mO2!s1'pO2!$o}5q!#Tl0!%]Y'!#k4-!,T|'!$zk%2B!#SR$!vb%!#S:%p,1S!#jw,=q!#jw~!#jwW<nQ<o!#pvU=!'$:$!#iK~!#iK0!vv$7oO2S=sQ9@!s5&!#hy%3?Q1N!sH-tO2S=u!s@19EO2S=vO2S=wQ9HQ3?Q=t!s+$vQ9IQ3?Q3?!#hE%3?!#hEC!xh'!#eY$!v]$!$RD1=!$tj~!$tjL!$Rn,!#dId!%Pp,<T!#bDF!%Nu$!#b2&7!%N_3Q!%NR[=y!s/$!#az~!#azY9m!${TA:T!#ar?rO4eg03[2S=!#41%O2O6!s$7g03[SS={!se/!%kN%VQ8|O3O4S=|eQ=|g03\`S=}Q7{!t=,QQ9l!1E|$7{Q8r!s/'!%l:'!%m='!%mp'!%n&'!%nW'!%o='`!sS4Y!tZ,!%lq'!s$%S=~!$P#0S>0f0O4Q!uA+QQ9lQ>0O4S>1eQ>1g03^4S>!&4I'7p+05TQ6sO2S>3!&x=65TQ6vO2S>4Q6wO3S>5!sG6yO2S>6Q6zO3S>7!sG6|O2S>8Q6}O3S>9!sG570O2S>:Q71O3S>;!sG63O2S><Q74O3S>=!sG66O2S>>Q78O3S>?!sG6;O2S>@Q7<O3S>A!sG6=O2S>BQ7>O3S>CQ5!u'$DO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2fcQ>2Q>5Q>Jf_!s1$7Q>If[!s1$9Q>HfW!s1$;Q>GfS!s1$=Q>FfO!s1$?Q>EfK!s1$AQ>DfG!s1$CQ5|fFQ1~!$R}$!s$/S>K!u1,>3Q2:Q!%WF'T!%WFYQ!#]a&>LQ!%WF-Q!%WF/>M!$V~'!%WF/>NQ8!&pw3>4!th&>N!%wB+5WO1O2S>!1/t3>6!sT-T!'/6$>P!sL48!sz63!#iJ$>!+~P3>:!sT7!/s}$>!/=_3><!t~74!sT%!1+43>>!sT677!sT%T!sT4@!t&7B!sT%U!sT4B!sT-!uL'5|O!&'61O2S>VeQ>Veg03^OS>WQ>N!xs%2dQ6k!$W9$_]S>XO2S>YQ!':X$>XQ6hQ8eO4Q2dQ!s=0uQ>O!s=6xQ>P!s=6{Q>Q!s=6~Q>R!s=572Q>S!s=65Q>T!s=6:Q>U!s=51QQ8!tA$fQ>YO!1UV3O3S>ZO3S>[eQ>!}4$!#@E/!%H'S!s%~!s%&5a!%H>C>\!sIC!s$CS>]O1S>^O2S>_O2S>`!z%$!$,m&4EO2S>aQ1NQ4EQ!sM%bO2S>c!sM&3e!v`$!/_{,_O1S>dO2S>eO2S>f!sv0!#3Z'R!#3Z'gO2S>hQ1NQ>g!wM&>]!ti%iO2S>jO2S>k!sl0!#4,$!#q`$>lQ!$/3'RO1Q1PQ>\O1S>mO2S>nO2S>o!#7R%pO2S>qO2S>rO2Q>2Q3?Q>_!#nf~!ua$!&#4'>s!#nf$>t!u>&>s!%V~196!#nQ6>u!#nQ8c!t#+v!#nQ/c!#nQ&=!-lN/S>w!#KrG9rQ!%b71AO!%b7N>!%]Q~!%]Q3!x,x>tQ!w;2>vQ!v]Ip!%hKrpQ9]O7S>y!#J2'!$-7E!$c]$!}f%z!#i#&>{!#p}PJf1Q9cO2S>|!#Jw$>^!#Ju0!#h0'3?!yAZ}!s/$!#W[~!#W[-4Q>2Q>cQ>r!s/$aQ>b!yU~!yU~!yUM!#oF@FQ!&fx/9pO7S>~!z#I!#d6%!#p1&:EO3S?0!#aA&!z#QQ1KQ3xf0O!/Ta$?!%ew&39f1!%[k$?2!z9;=!'NL'E!z:P?!sS%!#4U~!#4U~!#4U~!#4UX!$QwE!#gQ,S?4!y~I?0Q6`Q!#4t'!#4qT1Kf0!0:D&?5Q1NQ?2!#4y<!zH$!yi$O2S?6!ys[!tb%!#5/~!#5/4fQ>qQ>2Q3eQ>e!z/~!z/X!#?=+g!'zq'+03f!vuQ!$^Z$!}j~!}j~!}j~!}j~!%kQ&f!&_`'!%j|J!#?p/!&`G+!}w[f!#q}$Nf1!st$!#8[8e!yr^!sM%!}i~!}i6kQ>p!s/$hQ>j!}i~!}ia!%SX-k!#K;&?:!s-&;Q?:fT!w2Q!s;%!}~~!}~~!}~~!}~\<S!}LXi!}L_Nf0!#n%%!}L&i!#<A<1LQ?:O2!y@V!s5%!}L~!}L6oQ5|!s/$lQ>n!}L~!}Ld!#XE$kO1Q1V!$J1'k!$UN$e!w-Q!s/%!}H~!}H~!}H~!}H\=2!}HXm!}H^!$[b$!}A$m!}A@!y>+!yJb!$,I~!$,I44!#oW/!#aG-g03`kS?@!#oN%U!#oNP>g!#o</R!#o</?A!#o<8?BQ8OO2S?C!$2c$?CQ>^!$3/'!#c/&?@Q?BQ8PO2S?!&S0%?D!sO>]O2S?E!sO&E!#Al$!sO8^O2S?F!sO&F!#7o$!sO8iO2S?!%\6%?G!yv%2!#mF/S?HeQ?Heg03b5S?IQ?B!#m9%5jQ1rO2S?JQ6n!$il%8OQ>^O4S?KQ2dQ!s@0P!s@&L!s@4]Q>dO4S?M!s@4^Q>iO4S?N!s@4iQ>mO4S?OQ2fQ?JO1S?P!#l:,?QO2S?ReQ?RQ1~Q5|eQ5|eS?Sg03cDS?T!xz&V!#uJYS!#@u'U!y40S!y41V!y48Q?!x`$WeQ?WQ>2g03dSS?X!#|c%U!ti&W!tiZT!ti+Y!ti0T!ti1Z!zw:[Q6ng03eaS?\Q2bg03fmS?]Q!&rQ$5LO3S?^Q2hO4S?_O4S?`Q1JQ!u4-!sh$Q!sc$Q?]Q!&r=$!'{s%!2Jt$?aO3S?b!sk&cO4S?d!skB!&r0$pO3S?e!s^&fO4S?g!s^BfQ2UQ!t>%h!s^&!yg$j!#lb$?kO2S?l!#l]$!#o9%vO!%`y$M!vd&m!#lpz!#l<%S?nQ97!#lV/:5!#lV6?o!#lV8!$]?'?p!#lV/e!$\%0=T!$?i'?q!s/'r!#;E~Q!#abP!%-=$?0!#;2%4uO2O3S?s!#;7V!#aY'2KQ?2!sr%!#aWCGO3S?!+@b$!$AH~!$AHW!zCx?nQ!yk2?pQ!y&~Q6\Q!#`fJ!x|25!'0M%N!%GP+!y#Q5Q!%Bg$?2!sr$!|@$!y#8!#`c,G!#@~Pu!s/$!#@~~!#@~1J!{K,9iQ?[!&`8$?v!{V&!uh'v!uh,O2eg03h9S?wQ?[Q?^O2eQ2bp-0g03iDS?x!#6;&_O3g03iaS?y!#6\,g03jkS?z!sL-S?{O4Q!sv&{!'2}/101eQ?`eQ>2Q?dQ?l!#6e+2VO2S?|!tq&2QQ?a!tq&S?}!{S~!{SXQ6MQ2NQ2PO2Q9A!'^/,Q!#7I0!$P\2!$a{8!$WK&1!$W[4!$X/8bO4f3!%c90!%c6X!#7+L:jQ9:O3S?~!#r[&!$UnA!t$F!%$|/!2d1&O3S@0!t239ZO8S@1!%^CD!$YW\!$nP$79!'Cw+:?!&9_[:kQ!&O|L!w,/7PQ:>O3S@!tT'S@3!$X+W!&6B99f!zk+f2O2S@!/XB&@5!s/%!#3J'f3O2S@6f4O2S@7Q1JQ@6f6O!}e+Kf3!%Qe%!{W0!#6?2!$W^-!&64;n!#@?&@!&+h$Q@8!#F^$Qf1fWp+04DO!#l8$!#<uMS@!sS%!#6w~B!$Jo'KQ:w!~q'S@:!&4C,P!$z?$@;O1S@<!s<'N!%WO&PQ2Q!&48%!sd'=!%X^,@>Q:|!sA,?Q5y!#85+@=!#Ng$@=!sE$!#CU'@@Q:~!s[,!',+$!tV$2S@B!sf$!s7$!sf%KQ@=!&$T0@CQ;1!sf,DQ@;!u-'Q!&$S-@EQ;2!sN,F!sN,@=Q2N!sN,G!s_$!s=$1!&44,[!xf+HQ!&3v1\!&3v7!'O}&O2Q7k!vD/I!&3v+!'PI'@J!&3v%9!$U3$!#b\&!sZ'K!&3\+!'7U'@LQ!&3Q-!z`+^!sG+M!vQ&M!vQ2N!&3c+!sS,O!&3c5!'82&!vg0P!&3c+!'8R'@Q!sd,>s!sD&`O!&3Q+@R!s|,!$8C'@S!w%$2Q1rQ;CQ;EQ;FQ;HQ;IQ;KQ;LQ;MQ;NQ;OQ!&07$!&0,$;RQ;TQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q!&,V2oQ5p!#<r/!#<lS!#<`,!#<Z9!%b;1!#4q/1!$ms3;{!s/'d!s+$eQ:XO3S@T!s=&=hQ;oO3S@UO!%zw&S@V!sl&@VQ!$mq,S@W!$mt?!&Mc':f4Q:_O!%z1-!sJ-!&Lr$@X!#=+y6`Q!#;j'S@Y!$kGB<?Q:IO7O8S@!%&;C!s=:!%zqV@0!%zf2@[!$'II~!%uk2@0Q7PO3S@\!%un$@]!#Ij+!uHB!%ryQlQ<GO7Q!%q=F!%n^D!%m|,!#LJE!'2/'?a!#LJ3S@^!%li%@_!$oSiB012b!s+$ci324__p6pB0132!}4B5yQ:p!#41&`Q@;Q!%lP'@a!#5D&Kf4Q2MO2!#;,'f!&gc%S@bO!%kV-Jf7!#Ij$f4!%jc$@c!%i},8Q1KQ@c!%jc2:Q1KQ<^!%k43^!%jN85!%jN&!#;6%2Kf5!#J~+!#@N4S@d!s;2!#@]6!$q=5!s+$!%ij%pB1132!&if$<cQ<dQ:K!$Og$fW!#;w%efWp!%ic,!%ia$44p+048p+04<O?S@!xS%!#V~~!#V~+K!s+$d!s+$!%jr$!tL%!$fL$!'5E$i!s+$j!s+$k!s+$!%_B$m!s+$n!s+$o!s+$!%X/$!%gD$!$mn$s!s+$!#YH$!#R{$!&RQ$w!s+$!%gy%!s+$!$g,$z!s+${!s+$|!s+$!$CG$~S@g!#RN8XO2S@h!y/+KQ2KQ@h!x[,O2e!#QQ&b!#RI'Q!#RD+cO3S@iQ!#RB/Q!#R=+!sE$j!#R='@j!#R=5d!#R=$gQ?kQ>2Q9AQ1KQ4q!#=5%k!#ZW~!#ZW~!#ZW3!'3E-_!#YrO9sQ9f!|j4Z!$Oj/CO3S@!yp%!#_b~!#_b~!#_b~!#_bh!$OKJ!#:>14pO2S@m!#_e^>!#[0%f1!st$!#7/0!y$0?!y$-!su$!#_cH@!#48$!#_c~!#_cCSO2S@o!$s=$!#4;'o!ug,!#4;,e!#4;6fO3!#48;fO3S@p!#48+p!#485g!#48$j!$,u%!tm&^O2S@q!t]&2]!#_O,@r!{@~!{@_!#^yF;O4S@s!#^F|<B!#]+2!#]#]:kQ:=!sq/3O8S@t!%BPY!#Z0&1!%]<$2Q!#Zl-@4f3!#ZU-2!#ZU/S@u!#@s9!#75+Q2]fG!}8%!%B^MS@!'C7~!'C73Q!&g8%PO2S@wQ!#Y`+\!#Y`,]!&fr+!sN$x!#VB-yQ!&fp%!sA$z!#Y`0!%iE%@x!#Y`1{Q!&ff%!s[$|Q!#YU/x!#V&%x!#V&1}Q!&f\%!s[$~!#YU,]!#Ul-A0Q!&f]%PO2SA1!#YU,x!&f`,SA2!&jj%@x!s+$HQ@IQ@JQ@KQ@LQ@NQ@OQ@PQ@QQ@RQ!#Uv~!#Uv~!#UvN!#U|-!&TC+q!%DE,!s/$<0Q:X!$%&%!&R>5w!sM,!&R5&!&T#&A3!t+&A3Q!%E/6!&OfD!&M9[!#UEG<H!#RxF!t0;!#TTI!&KA$!#T8M!&HUr<KQ!&H$><MQ<I!&JjF!tDRPQ!&FE><RQ!&EU$!#8hZ!&ER;=O6SA4!#9'-^!&CX+!#Uj[`!s+$!&CC5!s+$!#Uv%p!#UnF!s%%<X!#67%<Yf8!#5I&Q!#Uo'!&B@+P!&B@&!#Ue'!sH$f6!&A_,!#U,$2Kf6!#Ur$A5!#UI,<Q1KQA5!#Ur2!1<<%Q39f6Q3xO!'?`$SA6!sa-?!sa$6!#V+5<`O2fA!#U}'7!#U}>!s+>!#V-<!&@~Gp!#V:9@e!&@q=c!#V;2!#<V$!#V8~!#V8~!#V8zA7!#H{8fO2SA8!#V80A8!#V87h!#H{6iO3SA9!#H~;!sE$:!#H~'A:!#H~5je!$EI,g03kHSA;!su/!$A^$!sx$O2SA<Q?_Q2dQA<Q?c!s/'f!s/'iQ2fQA<O1O3SA=!$@V%A>O4SA?eQA?Q7zQ6kQ6kQ>XQ1rO2SA@Q5jO2SAAQAAQ6kQ!s7$p-0f0!sM+p-0f1g03lWSAB!+8~%6nQ1=Q5j!'=Y+!$?X$]!$?XY!&|N'AC!$?X/Z!$?X/AD!$?X7f1O2!'y{$f!'x>$331si341kn200112U000121133134i351a!s?%35!s?&2U12WpB0135SAEQ6n!u~%Q6n!uy%!$@I$O4Q4aO4SAF!w7$A!sN7XQ2UO4!&=6+SAG!sS=SQ2M!s{+H!sN=QQ4s!sN+I!sN=f!tK4J!tK@[O4Q4]O4SAK!tK?!ts-L!yx$AO1SAMO3SANO3SAOO3SAPO3SAQO3SARO3SASg03mbSATg03oD!yL&!25N%SAUg040LSAV!s?'zQ3x!+1L%7mf0!+C\&mO2SAW!$Atz!$AZ%SAXQ:6!%w18f!zV+!+XC$SA!,`#2A[!$B18!%wk'A\!s~&!s>+!%w47i!sV&!#JR'A]!s/'^!$3gG!#S52!#S/%!#Em'!#RO@aQ7N!&k0,!#?>9!u'$!%|3%2I!'gWQA_!s/$!#P+~!#P+,SA`!yNxAXQ!xa2A\Q!wiJ!#`@A!%&>V!%%S'FO3SA!x4$!$Fm'!$ATGsQ<8!#`e%!s7$Aa!sr&b!#I\&!&NJJQ39f0!#BY%c!#Bn%0!%&:$AdQ4uO2SAe!#<W+e!'9z$2KQAc!s\&f!{e&!&Np%2sp!%\yOA!#?a$!#a7~!#a7-:i364FRfvpB2136Q!#;cCX!#;cYU!#3Q'h!#;c/U!#;c0i!$T=8Aj!$CZ$Ak!'|l-O2SAleQ!s&'7zQAAQAEQAGQARQ!#7?'2K!'59'PO2SAmQ2!tW$n!xN%Q2LQ39Q3C!%}%'2SAo!sR&pQAmO2!s@/qQ2V!+EP'3R!#:G'1SArg041]SAs!#8I%ArO2SAt!#8Iz!vz+!%@0'Au!#8/%!%@8&A!zo$w!#8f/!&1>%!#8Q2x!#8Q8!#93+y!#8Q/f!#8Q0:t!#8B+z!s/'{!#8B~!#8B-6a!#8BM!x:+!#8GP!#H]$!#8G~!#8G/}!'=R'!zF$~!#aQ'!s;%!#aR&!z\$!-+$&PO2SB0!#aS,B1!'=R'!sB$2!#aT/B!,v1%B0!#aT0B3!'=Z'!s\$4!#aU/!s\%KQB0!#aU0B5!'=Z'!s\$6!#a-+Am!#aV-B7!'=Z'!sO$8!sO,B!%l%$!sP+9!sa$r!t:$rQ@:Q@>Q@?Q@@Q@AQ@CQ@DQ@EQ@FQ!$<Y4!}x'B:!#e'+Ao!vW-p!#e'$!sN+;!vV/<Q:|!sA,=!vU1;!vU&;!vU2>Q:~!s[,?!vT1;!vT&;!vT2@Q;1!s[,A!vS-p!vS0BQ;2!sN,C!vR-;QAo!sN,D!s_$!s=$!$?Z-!&;-'BE!$?Z2k!$?Z7!%$O&O2Q?:!v9/F!$?Z+!%$s'BG!'LR8l!sG+H!vR&H!#DN0BI!$?t+!sS,J!$?t8m!sG+K!vk&K!vk2L!$?t+!sS,M!$?t5!$HI&!w%0N!$?t+!$Hi'BO!'LY5o!sd+!s5'!sk,P!t3,!sM'SBQ!se/60!s>+RQ!#iE~!#iE~!#iE/Q!#_641!#iH3!#hy+h!'<03q!#i&+;o!#>@'!&/C,!#j,+~!#j,2;{!$A7,YO3SBS!#j;<!'?<'!$Ar&!$Ad/s!tI'!'=^,!#jE&SBTO3SBU!$A^7!s+5!'<E$7O2f:!$WX+!s22:^O4!&1/1!sc/9!sc4<5!sj1!'=oE8!tPA!sV4:!sV25!t<0!$Yt/SBV!#zUY!'8MJ!'fL%BO2SBW!'8?6!'=5&3tO1O2O3Q:f!'=#-BX!#nl|R!u1G59O2SBY!$F8/!th%Z!#oL~!#Mj'!vN%BWQ9[O3Q6aO3!$E85:eO3QBY!vW0[!vW|!$$AF;!#ObG<;!vv6\!vv~!vp1:!vk8=YO3Q<;O3SB!#shL!vk~!|2':O2SB^!vv'A4!#vg~!#vg%!}i/@\QB^!yx-!tIC!{BAf!$Mx/!#t`Y!t1ABQ!%Yl+!v`%`O2SB_Q:F!u=+!#uH:>O6!':mD!tM@@2!#Wr+=Y!$dJ$B`!#X`MB`!~L%!sl+@2!$iH&!uJ$:e!'GT$6aO3!w],!'t~'SBa!#wFhi374__x7pB0137i384__x!s`$38i394__x9!s4$9i3:5__x10!s5$:pB!&?LH!s%5!';u'5!#Ic&If:O2f6!#FC-b!#IH$f<Q1Nf:!#I>1c!#xF+39Q<_!#P@+!#xS+5O2f!#JP/d!#JB-f!#JA$f!#J@2eQ!$P9-9!$P916O2f<O2SBf!#yR'!sz/<!#x1$!s@&!so'f;!sg,7!$OR$!#z81<!#z8$!$P$-;!$P$&D!#y;'!t^%UO2SBgQ2Kf:!s3&h!#^''Bh!v#1!sN$!st$!&CR$!sB'!s$%!tQ%!s+5SBi!sA;!s++!#y}G37!s+$8!s+$9!s+$:pB!&Ch53lQ1Nfe!wQ$!vi&WO2fCfWf^fe!#z40_ff!#z8$fcfdfjfkp+022p+04KOFSB!#xS$!#z9~!#z9,i3;2r4pB213;i3<2q!s2%<i3=3H28!s3$=i3>3H!}H%3>i3?3H!}[%3?i3@3H!-AI$3@i3A3H!-Ah$3Ai3B2r3!s2$Bi3C2q!s2%Ci3D3H!-BG$3Di3E3H!-Bf$3Ei3F3H!-C,$3Fi3G3H!#zT$3Gi3H3H!-Ck$3!u4%!#|;~!#|;jBkO:!#cq>Aj!+9_8O2SBleQ!s&'!#bO+HQAQ!#bO'p,!+_^&!#ri$g043@SBmQ!#rdyAvQ!#`L1AyQA{Q!#nj~!#nj4!uQ~!uQ5!#ng{!+C$C9!s+$;!#n/+!'=EQ:O!#6M%9=!#mR$!'=9aB!$OW~!$OW4!|EDSO2SBo!&Cz-O2SBpeQ!s&'!|C,IQAPQATQAUQ!#|31!+/^$7mf0QAWQ!#u[~!#u[~!#u[O!#uM$!#t~%!%=R'sO2O3SBq!#D%Nq!zZ+!#uUU!#uK$Ad!-Kc$Br!#><+!'k,$Q!#u6bB!#7l$!zn~!zn1p!#u-@Ak!'M+-O2SBteQ!s&'!zi,JQAO!zc,AnQAqQ2^!#re'ArQAsQAtQA}QA~QB1QB2QB3QB4QB5QB6QB7QB8Q!#iF2wQ@yQ@zQ@{Q@|Q@}Q@~QA0QA1Q!$LJ1B:QB<QB=QB>QB?QB@QBAQBBQBCQ!#fo1BEQBFQBGQBIQBJQBLQBMQBNQBOQBPQ!#bg$!#bU~!#bU~!#bUW!'{B5!#bL,:Y!#ab<g!s_4!#c?'!#bN&=hO3!#am7BT!$M,,!#^fD!#]?D!#[wD!#ZRD!#Xk~!#Xk0<A!#Xk$!#XR6!#Pij!#Pa$!#PY$!#PQ$!#PHbBbQBcQBdQ!#Nf4[O2Q!#NU,!#L2~!#L24Q!#K>~!#K>4pB213!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$3!t-$!#J8~!#J8ru!#@qDf!#J89veQ!s&'!#90+KQAN!#J84\Q4]Q<qQBm!$+Y%<qO2SBw!#Gk~!#GkW!$&{f!+o}$jO2SBx!#@W'!$'-Ej!$'%QB!xK%!#L^~!#L^~!#L^~!#L^;!'brB!#iU%hQBx!#L^X<k!#Do%<j!x@$!#L^c!}r%!#L^~!#L^HBo!'LK-O2SB{eQ!s&'!~^,LQAM!#LS84f!#LS~!#LS~!#LSj9:O3SB|!#LKN|!#LKg2MO2SB}!#LK+}!#LKi~!s/$!#LK~!#LKQ!#T60C0eQ!s&'=!za&!&p]2g044bSC1!#LZ&j!$Rt%AFQASO3SC2O3SC3eQC3Q5lQ6U!$Ri$C4QC2O2Q1qQC4g045nSC5Q1^g047;SC6Q2y!s%i8iO1SC7O1SC8O1!s$MSC9Q6dQ2dQ2bQ2h!s/&!s852hQ2fQ2bO1O3SC:!#IN$SC;Q2dQ1?Q>XO1Q7tQ>XQ8UO2SC<!s?6!+s1'C=!sD6_O2SC>!s?6fO2SC?!s?/!sf8jO2SC@!s?6S!$-/$!s<&!u7%!%|G'!u=%Bg048USCCQ1}Q>ZQ?QQ3!~H%!$H^Q!+^I'CDQ!$H^-V!$H^/CE!tK+2QA>O5O7Q!yW%FdQCFg049gSCGp,2fxQ1^QC6QC9QC;QCB!tl&A>p+05Z!tnK7c!t\0W!t\1H!v#,IQ82!$J=$Q1}!,rL%XQ21g04;8SCJQ8TQ25O1SCKQ2d!v}$8!/+n%!s4%TQ2FO1SCL!s7'Q!sN,4\O1SCM!s7-]O1SCN!s7-^O1SCO!s7-_O1SCP!s7-`O1SC!s{+RQ8XQ>PO2SCR!s:'e!s/'S!tc,1L!tq,o!s=9m!t3,8>!s=,8Q8?!s40@!s4+>!tw'>!to'>!tg/f!tg$!s@'R!si-F!sw0G!sw,!u$'>T!s/'U!sO-K!s]0L!s40M!s40N!xO%!{V$3!s$GSCS!sC?TQ2fg04<GSCUO1QC7Q!&%h$!&&g'!&&V'!&&E'!&&4'?OQ!&&=12zQ>i!&oj$!s=0!#[}%!sB8~!s=84\!s=9]!s=9^!s=9_!s=9`!s=9a!s=86g!s=889!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=%!&2@-!s$YSC!&1H'!'0A$?\Q?^!s/'b!s/'e!s/'hQ2fQ?\!#7k$W!s]'f!$rt%?\O2O1SCX!sL'Q!$s7$AAQ>XO2SCYQ6n!s4%QAL!,vH$CZQ2dQ!s@0KQ8j!uk%!s=0J!,xm,C[!sE4IQ8fO4SC\!s@4HQ8_!sv6G!sv,!sB4FQ8UO4Q2fQC!&{b'SC]!vJ+9SC^Q>0!#By%5lQ6kg04=SSC_Q6U!'2t$2SC`Q6nQ!s9,Q!s[$O4SCa!#C#%`g04>bSCb!#<b+6d!#<e%!#>Y4CI!#=S%SCcQ!'4'&8QCaO3dQ6eg04?iSCdQ16!'];$6f!-?v&qQ16f2O1f1f0!'7^&g04@GSCef3f2O2Q!s/$!'mj$Cf!$-6-QCe!3=q$!s/%0O2!sh&6f3O1!sA$!$0K&CgQCf!sB&4O1!t$$!sB&g04A1!5n}%3f0n2!'VA%0012!s-%0i3I2b2pB013Ii3J2b1!s2$JpB012WSChQ!uR4CgpB113I!s+$JpB1!sO$if0Q1<Q20Q2:Q1}O1SC!+#;'}!w@%!uM$!sK%!uO$Q1<QCjO2O3d!'cA%~SCkf6f5f4f3f2Q7bQC4QC2!s+$!#Hb&!$dx$[!$dxP;8Q!#AP-X!#AP0l!}D+!$df/Cmf0O3i3K1l!v3$Kf1QC5!yL7cO7f0O6ON!-5u-g04AUSCnQCmg04B`SCoQC^O1SCp!y#%JQ2aQ1qQ2bQ!5\-$4CjSCqg04E8Q>Zg04FFO2SCrQCp!$Mf$hO3SC!%s+$!-4I,]!yY'!,^~-0!tP%GOSCu!%#5%YQCmQC^O4!-7_:[!#D9%YQ21O5SCv!-7b-:Q9i!uA%HYSCw!uA&xO2O1g04IaSCyQCm!se$g04JnSCz!sJ&{O!3g]&!$54&!-5~$!-9B/Cn!xH&\!xHQ7d!xH0Y!xH1|!xH:}Q!wK0!vr5!0tH%SC~!vr2Q!vm+ZQC}!vm@!0vu%5!0v^$SD0!vm5}Q!v`%QCyQC}!s|&!vN9!-<hF!3}&%5!3}&8!s=&O4SD1Q!-<k7!5j$%D2!s?-!-<;3Z!'aP'ZO!-<;Y!3}9?SD3!y>1f0!y:3^!~\R@!y:0[!y:0D4!y:9D5!y:C!3:t%SD6!y:<\QD5!y:@!3=I%5!3=2$SD7!y:4D5!y:-D5!sS%!y:4!v=0_!|QRk!v=0\!v=18!v=:9QCpf1!v=67!#:r$!vC&a!vC':!vC<]QD9!vC@_!vC&]!vC&;!vC+1!vC'9!vC/9!sS%!vC2!|OG!4'b%5!4'b8!s=&O4SD<!|O,!|<A^O!%}y,!|<Y!4'^?SD=!|<4!xw+a!xwQ@M!xw0^!xw1>!xw8QCpf3!xt86!xt-!37i%SD?!xt<`!u&&b!u&Q93!u&0_!u&1@!z{:A!z-@!3;P%5!3;9$SDB!xw+!'II&DA!z-/A!sS%!z-4!v147!v1-e!v1'C!v1<a!v1&c!&[sQs!v10`!v11!%;H8SDE!v1@c!v1&a!v1&F!v1+5!v1'E!v1/E!sS%!v10!}7G!43&%5!43&8!s=&O4SDG!}7Kb!}7+b!}7[gf1O2SDH!}:=I!}:4!xh29!xh$DHO3SDJ!x_<d!x_&f!x_QAu!x_0c!x_1K!x_:L!x_@!38U%5!38>$SDM!wR+!'Q9&DL!x_/L!sS%!x_2!uR-e!uR&g!uRQ:5!uR0d!uR1N!uR:O!uR@g!uR&e!uR&P!uR+9!uR'O!uR/O!sS%!uR-!{1G!48D%5!48D8!s=&O4SDQ!{1Kf!{1+f!{1[!48@?SDR!#9B4!x-'g!x-&i!zZR!&a70f!x-1S!#9J9!x'>!35'%5!34l$SDT!vx+!'Wf&!tv%j!tvQ=T!tv0g!tv1U!y~:V!y=/V!te%!y=0!u:9k!u:&!5Bq$SDW!u:+!-^B$5O1SDX!sH,O4SDY!'mL&SDZ!s~0!sd3!ux+k!|xRt!ux0h!ux1[!ux:\QCK!ux+\!u%&fQCU!zZ$!u}A!/Jo%5!/Jo1>Q!ur%!/Jo&SD!%FG%ef0O1QDYQChQ!#Vo'6QDX!,Tm&5!#Vg26!#Vg'DX!#Vg0D^!|%&!674$25Q1~g04L7!s4%O2dO3QDXO3SD_Q7bQ1=QDX!sV$!uB9!32;%5!31|$SD`!uE+@f!s?-O4pB0130f1Q26f0O6SDa!sy;!4At%5!4At1?!#3G%!4At&SDbg04LZSDc!#4BCo!sy&m!#4B8!5@+&SDd!#4BJl!#4B'l!#4BY61!#4B@e!#4B-f@Q>2!{e1!w0-!u=&!w1'SDf!u1-7f@Q29O2SDgQ!6?T,Dh!sJ3<O2SDi!#Rn-j!sI3?O2SDk!v&3k!v&+k!v&,SDl!sd3CO2SDm!t//n!sI3EO2SDoQ2GO3SDp!sD3JO2SDqQ2WO3SDr!sD3ZO2SDsQ2_O3SDt!w:17fB!#EZ+6!38G5SDuO2SDvO2SDwO2SDxO2SDyO2SDzO2SD{O2f0Q>2QDhQD{g04M4SD|!|,$g!#4+/n!#4+P?:!#4+/k!#4+0}!#4+9~g04MRSE0QCT!xK$O2O1!xL+f<Q29O1SE!+e]$=!xe,2SE2O6QDh!~9&!s?'!~?$qQ1=f0!y:-!}i%QE2Q27fA!t6$!}q$E3i3L1!$CP$L!v2$jQDzQ!v,&i!#?2&~Q!tn&<!tn+!xg$f<Q2<O1SE4!tm+!$%q&E5O6QDj!tl+!#za$!tk0!yR&!tj%SE6QE5!tm&<O2SE7f0O6!th-lQDy!th'k!th4?!th,!{40?:O2O1SE8f<Q2?O1SE9!tz&E8O2SE:!+/7%!s{$E8O3SE;!u',!#3'/BH!t0$!u:1!|L/mO!%95,!|L'!#6+%T!uQ&?!w@'<!uQ-nQDx!uQ'm!uQ4C!w;5CO1SE=Q!w'%n!w'2!vh/C!t='>!t=-pQDw!t='o!t=4E!t=,2FO1SE?f<Q2EO1SE@!vY'?O2SEA!vY,oQE?O3SE!+1n$=QE?!vE0G!z@+!#;>,E?Q2G!#;>&F!#;>1E?!#;>'2G!#;>/!uO&E!uO'C!uO-rQDv!uO'q!uO4J!uO'Wf<Q2JO1SED!zv'WO2SEEO6QDr!vl'W!u90W!|S,E!tQ&J!tQ'F!tQ-tQDu!tQ's!tQ4Z!tQ'_f<Q2ZO1SEG!tQ'_O2SEHO6QDt!tQ'_!tQ0_!tQ,H!tQ&Z!tQ'I!tQ&2aQ2if:f1g04N\f1Q2gQ2gQ6ef0O5O2i3M2Hr!sl$MpB0120SEJO!'z>3i3N3Hms!sz$!$9|$~i3O4__rc!s:$O!sh$Ni3P4Hinv!s4$P!-`#$n21110000101!+R6$0!+Hs%i3Q3Hf!tK%Q!sSER2HR!sR$R!sRC!#<F%!sL&0!sL-122000i3S1e!u-$Si3T5Hacc!uQ%Ti3U4Hac!uK%Ui3V4Hsok!s4$Vi3W3Hfb!s3$Wi3X3Hv!s3%Xi3Y5Hpin!sk%Yi3Z4Hsc!$uu$Zi3[4Hsc!$uv$[i3\4Hneg!u?$\!+Ts'!%Ci&NO1O2!+;c%!+-w,!#9u$R!#9uP!-{t'!/#X'!-{i+!#9l2EKO3SELQ!-x_+!+,v'!+-0'!-w>,2hQ8aQ!-w%/EM!sE'!-w%$p!-w%24m!#8U$N!-w%$EOO4SEP!s[,EO!-w%8EQ!tX4!t0%hQ4aQENO4SER!s@-SQ4m!tJ$jO4SES!sZ1w!s@$TQ4yO1SETO4SEU!uM/g04Om!u&$jg04P_Q5d!-0#$2SEV!sy&W!sW2QmSEXg04R_Q!-x3-jO2Q8lQEV!s9$!%%C%1!sq%Y!uV/Z!sv'!+2U'h!t0,6dQE!$7W+!s\-[!ui0!-z-'C7O1SE\O4SE]!wv1[Q!-yi,Q8nQE\!$?a$E^O2QE\O2SE_O4SE`Q8sO3SEaO3SEbO3SEcO3SEdO3SEeO3SEfO3SEgO3SEhO3SEiO3SEjO3SEkO3SElO3SEmO3SEnO3SEoO3SEpO3SEqQ!-ycG!-yMy!+=p4!-xF1fAO3SEr!%\q,!%0w+EsQ!-tx~!-tx59?Q!-th-9CQ9GQ!-mk~!-mk/ErQEsQ!-eo~!s+$!+>C\!-eRY!-e@'!#5i'!-e5+!#5i3t!%gI$Eu!-e7DEt!-e7@EK!-e7/ELQ8YQEpQ!-e2~!-e2F!xV&!-aI~!-aI4Ev!uT~!uT6!-_9~!-_94E!$f209{Q9}Q9~Q!-]jm!,1&4!-\x1fCO3SExQ7iQAw!#4q&yQ!-N\~!-N\AEz!xb~!xb5!-K6~!-K6]Et!-K6NEtQ!-K6-E{!#3c=Y!#3c0\QEo!-K6/EK!sr,SE|QE|O3eSE}!sn3\O4eSE~!sq-`QEn!-K9KEt!%1g$F0!-K9DEt!-K9@EK!-K9/ELQEMQEm!y^~!y^5!&YQHp!&|F@!-Jw'BS!+k0$F1!+jl3!%a<+!-I#`!+'d%e!%R%I!+jID!-GCD!-F%,9Z!$}__!-EG<9tQ:pQ:qQ:sQ:!+e~_Q!-Cd~!-Cd`KQE|!}b'cO2!{u5EM!{u1PQEl!-Cd/!0XI%Q6qfg!#Gw%6!}+$!}2%6q!-Cd36q!%td$6q!-Cd'!s1$Q:wQ4n!-@_%!-CI&4nQ!-7J,!sF'SF2!sj%!s6+3!#eW+Q:|!sn,!-C9,F3O2Q1NQF3!,gv/Q:~!sU+!-7N-!sU%KQF3Q!%qW-Q;1!t+,!-6v&F!%q;-Q;2!sH63Q4n!sH+F2!s:&1rQ;3Q;6Q;7Q;9Q;:Q;<Q;=Q;>Q;?Q;AQ!->]-!%5DwfQ;_Q;aQ!-7%~!-7%UQ!-3k'!%5++!%4r'w!#5<+;oO3SF4O3!+y?:!-2C,!sM5!-0T4!s_8!s/&jQ!'3M$!t9;!tn4;q!sX2!-/e;!&\df!-$X~!-$X64mO2SF5O3SF6Q9<Q!-$?6!,t[Z!s+$!&X-H!yfD<XQ!,s934mO2Q!,r},!,obxQ!,n\~!,n\6!s-$!%4Q~!%4Qi!#S|LEuQ4p!#C\DEOO2SF7!#C_>EP!#:h0QQEk!#Rk54n!#Rk$EvQEwQ!#Jb~!#Jb5!%%H~!%%H<!,l`1!~1%!&J`&SF9!sdAF8!,l``!#3M$:O2SF;Q1NQF:!%0ma!s+$!#NE~!#NESF7!#N=9!#Mv>EQ!#Mv3jQ!#M=-ERQEi!#cf/!3Fj%!{&&>!#Bm%4!,i7+Q4n!#Bm-!{@~!{@u!zCC9<QF!&RUB!zA-!#Bt$:QF:O3!z$~!z$l!#Fl%!#GX&!s1$!,%b%7CQ1N!sC'SF<!$Cx$!s<+9EO2SF=O2Q9HQ7CQF<!s+$=Q9IQ7CQ7C!,%Z%7CO2!,jyB!ys$!#I>%4nO!,%W0!yg~!ygM!,%Tz!&$L\!#6I,>!#6IG!/S8P!/Rf3!#6O$?O2SF@Q1NQF?!&?V/!{S%!,',[!s+$!#ke~!#keYEuQ4h!#>gEN!#[E@ER!#>d0SQEh!#6b/!0M4/!s/+f!,8:%!s@,!#3j'!sI+!#6w~!#6w`!,8A%!0O[+!#5Z~!#5Za!0#q+!-rx&!s7,!/jN0!uC'2SF!'d5$!s`/SF!-;6%!sB2!#6'$C!#6'$FAQFB!s+$CQ9I!s/$!/j:&FA!#6'D!y<4!$3-&!th+!#6=~!#6=o!#Mv8!#R_2!-b%$m!sD$QO2SFDQ:XO3!,NI6!&Dq2!/,E+!'_F$!'_,$FE!#7HB!,MOy!+#N$_O2!&95,4O2SFF!#?H&:lO7SFG!tLx_!,Z\0FH!#TFF7P!&<p%7KQFFO3!%K$$!/g7+FI!'u&^!,O6/!-Jp+!#eJ_B!%c_<!'s}$1KQ5_f2!&4g$SFJQ1JQ4A!%L^$f!/pp$Qf!0fl$3<O2SF!0R#%:r!,Mp2!#;G1!#fCU!#U4$!'to$5bQ1NQ=W!&R_$=Wp,1S!1`v,!#8@'Sp+01Jp+04<p+04@O!#6D$!#<b~!#<b~!#<b3F!#N|$!#q%Cj!#<bAS!#<b0UQEg!#<b/!33^%Q4yp+01n!#LF&yQ!#LF+y!#<M~!#<Ma!%b^`!#_R$yO2SFLQ9<QFL!%b^C!v1&Q4yO3!%b\N!s+$!#L>~!#L>2y!#L>+y!#=V2!ui%MQ1N!sN'SFN!#=J%!s<'!#=D$O!#=D%MQFN!s+$OQ9I!s/$M!#=D&M!#LIEyQ4y!#LI&y!#LI~!#LIr!yvC!#L%]L!%]nGFL!#K~1!zY=!x'-!#7:$!z^~!z^_!#KN_w!#KNET!#5jAU!#5j0WQEf!$#m~!$#mj!zI2!&_y4!'{q,b!&a1$`!,jn1FP!&_9Y:g!#@nB!{YF!-;;'!#ozH!s[&!-#j'FQO8O8SFR!$%=d!}m]B_!#E|0S!uBI!#g-1=YO3SFT!#r3'!$&Bu@6Q6;Q@6!#Bk-SFUQ:pQ=mQ1Kf3Q2Kf3f4O2SFV!#CG9!#CAC!#C;$!,iF+5\Q:t!/9,$!#C1':!,iF%O!#47$!$'1~!$'1[!$'-%j!,h{$EKQEV!$'97W!#3A0ZQEeQ7b!%gP&b!/>X,DQ!-9~$0!%zO+!-9~2FWQ!-9~'!0Tx-5\Q9j!'%{%SFX!'+L,FY!st<O!$%^$O!%Kd$0!td&2h!td3!sf'FW!sX3!$$2%!1r%$IO2SFZQ6OQ!1|q'!4]j%I!#Ie2SF[!1q~&!s\$\Q6R!s\1{!s\8]!1$=&!s\$^Q7@!s\,:z!sT3_!#71Y!1#~%!t2$`Q7C!t2,F!t`4a!#7YS!#>^B!/,KWa!+1X1!#>1;=P!++S'!#>&~!#>&QK!z-8!/Eo$!z-$e!{W680!{W+b!{W/cg04SmSFdQ!%Om$FcQ2hO3Q!&+7,FX!$2_'!s</b!$gX$2bQFY!sZ$!sJ%g04THQ!t3/!{_&FZQF[QF\QF]QF^Q!z/\F`Q!y_U!#7g5!/aw,!#=MD!#;[fFH!sHD!#;4I!&1O$!#:~1!#;$s!#:k$4AQ:s!xg/2Kf4f5!#W:b!+L}'A!0|N$QA!5l2$A!5cf+f8fOf|!'[[$!}$%!}4~!}4MO4O6!}88!#9b$Fc!#:/=e!}Z1!#fi1fQ!}=,fQ6dO3SFgQ3F!}3&3FQFg!|s,h!se1!|t~!|tOQ1!+~_mFH!,MC$F!|j,FH!+'7O1JQ=\f!v|$iQ!-Ep$1!#sT0!zS%f0Q3H!vl+p+048O!+'>M!s+$!z2~!z24!z&&f!z&<Q!z&0!sa+!#B[%YO2QE|!zF&!#B`0Z!$'A0gQEdQ!-z@HEu!-z@DEt!&&E$Fj!$Q??g!tS1hQEc!-z@=!$4^~!$4^;!-vZ~!-vZZFj!$0{U!-vZ-ELQE[QEbQ!$WQ3E[!sL1]QEa!-vnZ<!$VT~!$VT4!-sy~!-sy5!-sI8<wQ<{Q!-nLy<}Q<~Q=0Q!-m87ExQEyQ!-hA~!-hAlF0!-hADEtQE\!#\qA]!zl1`!-hA6!-fo'=8Q=:Q=;Q!-dD-==Q=>Q=Bf1Q=C!-TS8=Jf1Q=MQ=NQ=OQ!-_2y!-T54!-^'1fIO3SFkQA]!#^7IQ!#^-8!-T4a!#Yx$!-Ei+!#FiA!-]G,!-S{]Kf0Q=cO2Q4A!-Sh^MO5SF!+HD~!+HD]!{K&}!-S%60!-S%6!sU$!-\^$!-\L:!-\>,!-\'~!-\'/!z`~!z`,!-[3D!{&@=YQ7N!'9P5!z`]=dQ1K!-[JIQ!zA~!zAlQ!-Zvy=fQ!-ZW~!-ZWC!#mPQ!$2mBjQ!-Z>;=h!-Z>A!-YKDFQ!#W4d!-XZ[!/Z>B!-mb$!1^S6!-Vs~!-Vs$!$nw$=mQ1Jf9!-VW%!1]R$!-V,jKQ1[!#<m+!-V,~!-V,~!-V,=!-Uz2EK!-Uz'EKQE_O!-Uz2EKQE!$y/0!-UzU!-Uc~!-Uc/!~F%!-T_~!-T_5!-TS2=uQ=wQ!-Rr~!-Rr/!uj&!-P2~!-P2_Eu!%$MAF0!#V+?rO4eQ!-P,$EL!-P,:!s$3!-Mu+!sk$!%BZ%VQEqO3O4SFmeQFmQ!-P33Et!-P34E!%H9&!%CJ'!%Cu+!%DJ'!%D\&!%Dn'!%Eo'!%FQ'!%F|'!%GG+!%Gj&!%G|'!%HQ'EMQ!-PG2!s$3SFn!-PW2EtQFnO4SFoeQFoQ!-KMl!-K;'!#n3'!-K0+!%=A2Fp!-K2>FpQ!-Jz=FpQ!-Jr=FpQ!-Jb=FpQ!-JR=FpQ!-JB=FpQ!-J2=FpQ!-Iz=Fp!-IzAFqeQFqeQ>WQFp!wC%>ZO3SFreQF!-5\$`Q1JQ!-CV$!-C3$!-BK'!$O+1>^O2SFsO2SFtQ>pO2SFuO2SFvO2SFw!-B0~Q!,gD7!-A>1fDO3SFxQ:7Q!-?h~!-?h~!-?h?!uQ&!-;x~!-;x<FwQ!-;x~!-;x5!ue%!-7K~!-7K~!-7K?!uQ&!#Ep$!x8~!x86fQFvQ!-3%~!-3%5!ue&!-1q~!-1q~!-1q>!uQ&!#H>$!x8~!x86kQFuQ!-,P~!-,P5!ue&!#Jk$!x8~!x8~!x8B!#M8$!x8~!x85Ft!-2b%FAQFs!ue~!ue5!#^rL!#|gT!#|H,!1:kD!#]s/FiQ!1:L6!#|74=!#|7~!#|7Q!zr~!zrB!#\HNp!$h:FFD!'KE$!$h/>!$gjf!$ff[<HQ!$eNaK!sd->{!#\&mB012b!w5<@7QFJ!,A}$!$e+,:O2!#\?$!-KZ/!#\:[!s+$b!$4t$3FQ5bQ?;Q?:!$d}:Tp!7uW%4=p+04A!#\1~!#\1_!-7A~!-7A@!#8j%!uk%!#;=~!#;=~!#;=?!x8~!x88!-zX0!#P}%!$Hj$!-1|c!#Qf'!-1q+!#U}3y!-1s$F!1E^%Fz!-1J9Fy!-1s$F!0mo%F{!sO>]O2SF|!sO&|!-1s9Fy!-1s$F}!sO&}Q!-1s8Fy!-1s$F~!sO&~!tI=C7O2SG!+MK%G0!-2D6O2SG1eQG1eQ?IQFyQ!&}Y$!'-<F!&}}+i!-2@$G2!s@3C7!-1d$G3!&~B1SG4O2SG5eQG5Q?SQ!-1NZ!-1<'!xL,V!xL:!-13$G6eQG6Q>2Q!-1-b!-0t'!tI,Z!yo;G7Q!--\/QQ4w!-0a$G8!--\$G9O4SG:Q!-/<0G7Q?cO4SG;!s?5!-0514m!-05$G<!sw&=O4SG>!s^A!&&1$?aO3SG?!s^&@O4SGA!tW6iO4SGB!-0N$GCO2SGDO2SGE!-0S/xO2Q!-0Hy!,@,4!-/p1fFO3SGF!%}7+AY!#<#&SGG!#FT~!-/WawO2O3SGH!$M4'!#G<M!-/W2wO2!$D]6Q!-/F~!-/F~!-/FiGFQGGQ!-'p~!-'pFG7!%~q$GI!wo&Q!'Ou$GI!-'p/Q?wQG7QG8!,%65G9!,K30G7!,%3+G9O3SGJ!,%3$G7QGJ!,%34G:eQ>2QG;QGEQ>2Q?|Q!-'>~!-'>/!wK%!,x>~!,x>5!,\p6G7!,\p$GK!,,^0GK!,,^3G7!,\p/!,\b0G7Q!,\T&!s1%!w55;!w5%>QGDQ>2Q7CQ!,\I~!,\I/!w5%!#5M~!,\I,F>!#4eO9sQF@!#4U5!,\9~!,\9~!,\9i!|0&!,Xb~!,XbEG7!%}<$GL!%39$!|,+L!,Xb3G7QG<!#4U6=!#4U==O3SGM!#4U+M!|F6>!|F%AQGC!#?E+2KQ6q!+Cn$GN!te+6q!}l,!|i~!|i_!|l6!,XR~F6!$>O2!,XR/!,WgZF@!,WX+!,W6F6qf;!,W6S!s+$!~4~!~40!%zd%PO2SGO!+q-+!%zg+P!%{H'!sN+P!%z\+SGQ!%z_&!sA$R!+q-/GP!#N8%P!+Ml0GS!%ze&!s[$T!+q-/!s[%KQGP!%zh/SGU!%zk&!s[$V!+p^+6q!%zn,SGW!%zq&!sN$X!sN,GP!%zt,SGY!%~9%GPQ!,W3~!,W3~!,W3o!-,$,!-+?D@!+d=~!|y$6!,Tc:!-#>vpB!,PFE@`!+,{/4!%w>$!,~e,!,||lQ!,|<~!,|<~!,|<~2~!#=@7EOO2SGZ!#FG1Z!#FG6G?!#=@6@!#=@=@O3SG[!#=@+[!#=@5A!#=@$B!#eX%@qQ!,n^~!,n^/!#Ae%!,i7~!,i74!,QO6G7!$m<$G\!wN2\!#Jo7!,QO,!,QA0G7Q!,Q3&!s1%!w55Be!-oV0!,Q0,G7Q!,Pb$G9Q!,P}1G=!s/'@Q!,Ps&O3SG]O4SG^eQG^Q!+#%%!,P_?Q!,PZr!,PH'!#_+'!,P=+!#_+1f!,P?1!,P56!,P0=G_Q!,Oi'!,OE'!,N~Ap!,MY&G`!sN<EO!,N~2Ga!s{@h!s{+b!sN=SQ4m!sN+c!sv@w!sN+dQAQO3SGeO3SGfO3SGgO3SGhO3SGiO3SGjO3SGk!++L9v!++L-!}vw!++I4!,N61fHO3SGlQAz!+[Q~!+[Q5SGm!uh~!uh/!uT&!,Fr~!,Fr5pB!,Fjw!,FX'!}s,i!#iy;n!#^9%o!,FO1GpeQ!s&'!#41$G_QAGQGj!+Qv3!,E]+!+Qv'!w|x!+:r3!,DK1fGO3SGqQ?qQ!,A\~!,A\5GrQ!+g1BGn!+g1;GseQ!s&'!w1,HQGi!+g1;Q!+g+~!+g+2!vq&!~Y~!~Y7t!uT~!uT5!+d,~!+d,RGn!#[-%u!+6u1GveQ!s&'!y?+G`QGh!+d,9p!#92-!#6K~!#6K5!%fTF1!+>X~Q?0Q@mO3SGw!%_hG!s[%Gw!+c}hpO2SGx!#EH+x!+>Xg!s+$!#:>~!#:>NGo!&DF-O2SGyeQ!s&'!z^,aQGg!#9&2GN!#9&4Gr!+czMGOQGQQGRQGSQGTQGUQGVQGWQGXQ!#Y91!+cz~!+cz~!+cz~!+czC!,E6,!+bT~!+bT~!+bT\F5!+bT~!+bT~!+bT84m!+bT~!+bT~!+bT~!+bT~!+bT~!+bT=!#?=CEO!#EX9zeQ!s&'!#7_+bQGf!#QK9i!#??~!#??~!#??j!$2A%h!$2A${!#?GN{!#?GhhO2SG|!#?G+|!#?G~!#?G~!#?G@h!#?G/}eQ!s&'!zf,cQGe!#M@3!&DS$!#M@'!#Jm~!#Jm5!zb|!&[PB!yz%F8!,2v[F!->2%QF:!yg%!&[O~!&[Os!y`<u!&5|-O2SG~eQ!s&'!y`,dQAQ!#5H9x!#5H~!#5H~!#5Ha!$@M'!#52GH!#52hwO2SH0!#52'H0!#52~!#52~!#52@w!zP/H1eQ!s&'!#[L+!,::J!zP~!zP7!,6<~!,6<UGo!,6<1H2eQ!s&'!vk,!,6<JGrQ!+}VBGn!+}V;H3eQ!s&'!tJ,!+}VC!+}K~!+}K/!#^/%!+{'~!+{'~!+{'>!uQ&!+x%~!+x%NGu!+x%1H4eQ!s&'!y1,!+x%J!~B~!~B8!+t3~!+t3TG!,IC2H5eQ!s&'!+t3$G_!%<c<!+RT+Gn!#y\&FQGkO3SH6O3SH7eQH7Q5lQC4QH6O!+t0%!+Q\2!+rC5!s/C6dQ!+r]&!#}u%H!+SI$!+qR&!+rX/!+q`0!+r=6!#O'$!+r:@EN!sJ2!+rE5ET!sJ2!+s8CE\O2Q!+rh0!uL/9!+[:+G4!+rmP!+r['!#ta'!+rP,3O2QG]O5O7Q!wq%:dQH:Q!+rM3H8QH9!tL&G]p!+rMW!tN,H!uQ/;!+rD9QCJQ!+r79!+r/4!+r#'!+qw'!+qo'!+qg'!+q_'!+qT=EV!s/'^Q!+nD?H<Q!+,V%QC!z1$!$g%I!$fp'G3Q!+e8-!+e:'G!st%!+e:,G<!s/'?Q!+e0&O3Q!+dz0CYQ!+d^7E\!+cJ'!+dH'!+d74GdQET!+cs4Gc!+eF7GbQEN!s=6a!+de<G`QEOO4Q!+dW,!s$,9SH=QFn!#3J%5lQ!+dL3!sF$O4SH>!#3C%`Q!+dG1!z_%!|35H;!{H&SH?Q!+dG+H>!+dG$Q!+`X5H6!+`Xm!{[,l!xY-!#~f/H@!&Z{&!+`J6!uO%H?!+`J6QCnQH@QCoQH=O1SHA!+`@7QCqQCrQHAO2O!+`+%HBQ!+_m3!+<2+YQH@QH=!+5h1!+_N5H@QCw!tJ&CO2!+6]$H@!sj%Cz!s@&D!+_?~!+_?'!w/,|!w/<EQ!vA0HBQ!+^w?HE!u|5!+^]5HEQ!ut-E!sb&D!+^]D!+]v:!3sX7!9[k$!%K#$!+\i|!tF+!+\^+!vd4F!vd4!+\I?HF!vd6!+\/4HF!vd/F!sb&D!+\/v!u[,8!u[<GQHA!+[~,HBQ!+[a?HG!u[6!+[G4HG!u[/G!sb&D!+[G<!+Z`-!y9D^!y9/!+Yfu!vV,>!vV:QHA!+Y],HBQ!+Y@}!t\,@!x4<H!w\6!+Xu4HH!w\/H!tk%!w\4!uI+!+XX|!uI,!$CX:SHI!uI6!+X54HI!uI/I!tk%!uI0!y}1G!y}Nb!y}/!+VQ7HBQ!+V=}!vD,K!vD<J!vD6!+Ur4HJ!vD/J!tk%!vD2!+Urm!u/,N!u/<K!u/6!+UO4HK!u//K!tk%!u/-!xK1Q!xKNf!xK/!+Sn}!v&,S!v&:!v#6!+SKr!tS,U!wW<L!w0/Lp+05h!w00!+RE~!tr1[!tr<M!+R<,HMp!+R<8!+QU3D^QD_QDaQDbQ!+NS-!+Ml-!yFD!:fi$2SHN!yI%!+Lu5!+LM$!+L/-!+EK$!sv8k!z>,SHOQDzO2SHP!+ID,HPQ!+I?o!v~,}!v~<QQE0QH<!+I14QE1Q!+Hq&E!-/|$LQ>2Q!u0$!+H02!sm,!+H0,!&Yy1?:!&Yy%O1SHRQ!+HB'HRO2!+Bh+iQHRO3!+D@+!sk2BH!&Zf&H!+JK3!w<9m!w<,pB0130g04UHQ1r!t/':QHSQH!3zA&1=!$-m%2:!$sFy!-i1,6:O!,KM%H!1rE$!$\5%HT!3[996<!sW&!-i:5!$Kj76=!sW$f^O3!-zO46>!st&!so'!%OMLQ!$2e1!%OJ'F1!'8=A!&sQ/!1_^85Q<4!-T'3!sg95!-VE$!-TH/!&StY:gQ:l!%OWD!&+kB!3=C-!%PKY!$wzEBW!t1'!'7E/!$m\@T!-KX+7PQ:e!3VB/!$9O_!&_+<1r!'vJ+!$8k$FV!&rx$5O!+XG-!$8UN!0,%:6!4Xa&SHU!|4%H!;D=$!~k'6EO1!#3N$HU!&sL1nfop+04[!&_Q~!&_QQ!#i_08Q!+VPG!#70+!+VP&E8QE9QE:O6QE;Q!+TfC!sg,!+Tf1Q!+T_,!+T=C!sl,!+T=&E?QE@QEAO6QEBQ!+RUC!sg,!+RU+QEDQ!+RC&!+QkC!sg,!+Qk+QEGQ!+QY&!+Q%'!+PO6!sA$!wX%~!s2$!+P@%p!+P8Gp!+P1Gp!+P'g!tl$!y:$3T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i3]4Hpos!tR$]!&@521!&@5;!+vsEO!#i^%M!+iW8M!#I='!4eF@LO!&#u1!4eF-L!+vwVQ!+i[>O!#J+/ei3^5RD15!-Iw$^i3_3HwL!s3$_i3`5Hw3!$A|$3`i3a4Hlen!s4$ai3b4Hbsu!vw$bi3c4Hw3!s~$3c!x37!xY/i3d3Hsx!sS$d!sS?2135i3e4C17!to%ei3f3C9!~z%fi3g4C!u2'gi3h2Q!tP%hi3i3Q2!$Iv$i!t0+0!t];j3Q2!/~\$j!+X>Dk3Q25!sS$k!sSEl3Q2!tb%l!sSEm3Q2!s3$3m!vaEn3Q1!$LC$n!t$Eo3Q1!$Lv$o!t$Ep2Q!t#%p!wbA2~i3q2Z!}2%qi3r4L19!uc%ri3s4L17!vs%s!to?!sn%t3A0!}2%ti3u3Wao!s3$ui3v4Wlb!+Z`$vi3w3Ww!s3%wi3x3US!-R~$xi3y3L4!v[%yi3z3L8!uf%z!v;E{3L9!tw%{!sSE|4L10!+vX$|!sTE}4L20!tW%}!sTE~4L2!s4%3~!sTD403L6!tW$40!sSE13L4!tV$41!sSE24L1!zG%42!sTE34L11!xe$43!sTE44L13!w4$44!sTE54L16!tX%5!sTE62L!uZ%6!{KD473L1!tU%7!sSE84L14!w2%8!tUE94L16!tW%9!sTE:3L2!t%%:!sSE;3L7!w1%;!sSE<3L5!uY%<!sSE=4L!#G$%4=!sTE>4L18!u+%>!sTE?4L15!u,%?!w3E@3L8!xa%@!sS?2!sS$A2G!t#%Ai4B2G1!s2$B!s^+!#8@52135i4C3_H!s_%Ci4D3SST!s3$D!tmEE3SPB!sS$E!sSEF3_H!tb%F!sSEG3_H!uo%G!sSEH2_H!sR$H!sREI3SSS!sS$I!sSEJ3RTC!sS$J!wEC!#A\E2!7ZM%2!7ZM82!7ZMI2U!#A\=2!7ZMV2!7ZMMe!y?'K2A!|_%K!yx?!vf%L2A5!sR$L!sRC!y62!sL?!y/D!y%KM2A!zV%M!sREN2A!zU%!4Wf%!~I9!y#K;!y#&9!y#99!y#J8!y#?8!y#W=!#G]N4O3HHIpB214Oi4P3Hfl!s3$Pi4Q3HKF!s3$Qi4R3HIN!v[$Ri4S4HOU!#3o$S!yWET5Hstrm!sU$T!wlEU3H!#4F%U!sSEV3HHD!sS$V!sSEW3HPV!sS$W!sSEX2HW!sR$X!sREY2H!#4E$Y!sREZ3Hsp!sS$Z!#4EBi4[2H!#4q$[i4\4HGR!vd%\i4]2MF!s2$]!tAE^3_H!~M%^!sSE_3_H!~N%_!sSE`3_H!#<+$`!sSC!y>Ea3_H3!ss$a!sSC!sL$C!syEb2Zs!sR$b!sxH!#:zC!sL$!#4je2!sL'ai4c2MP!s2$!#P}D4d2M!z#%d!tRHC!sLH!ul~!ul1!u:%e3Hsc!sS$e!sS'!#7,:i4f4El!5'$$4fi4g3Eh!s3%g!xjEh3Ew!sS%h!sS=i4i3HS!z4%ii4j3HRZ!s3$j!t/Ek2H!#4V$!#SE+0!u>;l3H!u=&li4m4Hstr!s4$mi4n3HRG!s3$ni4o4HSP!#CV$oi4p4HSPL!s4$pi4q3HA!~R%qi4r3HDI!s3$ri4s1X!s1$!5-I$Vi4t2m!#;\$ti4u4reg!tJ%uo").
Qed.

(** * f + 0xcd8 (_tr_flush_block's return): block_start := strstart; strm = s->strm; to the flush_pending call
    (<11-15 pc>, a0 = strm, ret f + 0xd0c; s5 = S and s0 = S's shadow address stay across it) *)
Lemma fbr_blk : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 152) / 2 ^ 3 + 2147450880)
  -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X < 2 ^ 31 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xcd8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_block_start X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X)) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xd0c)) : word)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 8; 10; 21]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_12 ()) [] "#6z&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Eg008NS1Ff2f1f0O<g009mS1G!s]:Q1EQ1Ff2O8g00;HS1H!sO%5flush!sI$f3O4g00S4S1I!u;%\7S1Jf6g00Y^S1KQ!vE$CFS1L!v3/Mg00ZAS1Ng04L7S1OQ15Q1MO2dO3O2g00]>S1Pg01D]S1Q!t\&L!w+7!wQ$R!s|%SO1S1TO1S1U!s7%VO2S1WO1S1XO3Q!tq$Q1Jf7Q!tg$!sx$!w`$YQ1NQ!tS&Y!tS&Q1Pg00a3S1Zg00aPS1[Q1Zp,1S!tX11!s%$!xT$\O1S1]O1!tK%^O1S1_O2S1`g00BiS1aQ1M!sc$1!v#+bO2S1cO2S1d!uW:!s%>1!s%O!t?&eO1S1fO1S1gO1S1h!t|%!s$1S1i!s=7!sE,j!s,%kO2S1lO1S1m!v}/8!v}-1Q1RO1S1nO1S1o!w,-o!w,,Q1ZQ!v{71Q1n!tB,pO2S1qQ!vK%rQ!tK%sO1S1t!tK/9!tK-!wV$u!tC-u!tC/qO1S1v!sb/:!sb-]O1S1w!sb-w!sb/kO1S1xO3g00?VS1yg00@1S1zg00@MS1{g00@kS1|f8O1!{6$BMS1}Q!s7%Q!xw,!wJ$~O2S20O2O2f8Q!~/H!}P&;f:f9O<Q!tN$EfS21g00FmS22!yb:1!yP@!sA+!yA%23O1S24O1S25!xo226O!y+527!{$=1Q26O1S28!s\59!tz<!sT7:g00HH!v5=O6S2;!vZ1g00I`S2<g00J=S2=!sV$O1!tE$7O1S2>O2S2?f;f:O;!vj%KbS2@!wNM<f;g00M:S2Af:O1g00NZS2B!s2&P8S2C!s2&QVS2Df:O1O?Q1yQ1Ig00SNS2Eg00SlS2Ff:O1Q2F!tr&O3!sL%Q!sG$ULS2G!sG%G!sG-IQ2EQ2=!s?%!uT'O3O2O2!z9$VoS2HQ1>Q1>Q2HQ1B!s%$yg00WIS2IQ22p,3RNGg00XWS2Jp,2fxf@!{r$<!}E1!yY2!wr-!sD,]!wo%K!w~1L!x95MQ1NO3S2Nf>g00Z]S2OO5Q!tN'1!tN4!tQ21!s/1^!t/3!t9/P!t9&Qf0Q2OO5S2RO4!vy$!||N?f0g04UeS2Sf=Q1|f=O1O2!}5$Q!#<2B0O8S2TQ1y!x8$2A1S2U!s1%0SS2VQ22fA!#=+%5Q1zQ1Wf3O2S2W!s3$Zf4g01GhS2Xf3O1O2!t%$O2S2YQ!sc%6f5f4f3O5!#>h$!#>n%2Z!s/%i201vpB1120i211w!s1$1i221a!s1$2!y|&!#5\$1!#5\,RO1!vY&[!#;X%1;3S2\p,1p!vy%]O3S2^!sg9o!sb&_!sb$p,1SO1O3S2`!sU9Y!sU&a!#8d,!#8a$cO2S2b!#8B$2cO1S2dO3S2e!u-<3!u-+fO2!y`=!#3m$!zZ6g!sd&hO3S2iQ16Q15O1S2j!}i%amS2kg00bMS2lf0g00cZS2mQ2jQ2fQ!s/&a!s/'[!s/'_g00d:S2nQ2j!}Y$!s$$S2o!}^$dZS2pO3S2q!uJ,3f1O2S2rQ1JfBf1O2O3!xA'31r!x'$!~G&!s$,i241MpB0124O2i251R!s3$5O2f0Q21Q22Q27Q29Q2:Q!#6&2Q2?f=f<O;!zi$!#5YM?f>Q2Af=O1Q2B!s,%C!s,%D!|6$?!#4w'Q2F!s?%!#5;5Q2G!sB%!#566=!#566!tvS@f?Q2Af>!tv%!s,$C!s,%Df>!tv4>!tv>>!tv;>!tv5Q!#7#6Q!#6z,!#5M'DQ2NfBQ!#5a$!#4SUCf0Q2SfAQ1|fA!#4N+!#4&&Q2U!s+$VQ22fE!#3x'!#3/&!#3&$!~}%!~x,!~=%!}l%!}&%2i!{6$!zg'!z^%F!zj%s!za'!z\9!zW'!zR/!x-NBfAQ2Af@!x-%!s,$C!s,%Df@!x-4A!x->A!x-;A!x-6!s{/B!s{>B!s{;B!s{3!y%MHQ2NfF!y%]G!y%%EQ1|fE!y%BI!y%qJ!#4a-!x~L!w0+D!w0>E!w0;E!w04!s]/F!s];F!s]1!weMLQ2NfJ!we]K!we%IQ1|fI!weBM!weqN!we_GfH!vj;I!vj1g00e:!#9mCKfJf=!#L;&fES2t!sY/fK!sR'fJO8!sK%gVS2uQ22!sB%fJ!wB$g00hfS2vfJO1!s5%jCS2w!sM'p!sM,kRS2x!tY+fK!yw$g00l_S2y!sz%g00miS2z!z:%2yfKg00o7S2{!#A7$Q2?O3Q1=g010JS2|!v|$A!sw&0O1g010cS2}Q1@O1S2~O3O1S30Q!sP'fMf1O1Q!s?%!#=o&61x!wR$6!wP1!tP$!v21L!v2+K!v2$Q!v,%!s=$fK!zI%2vfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|^MQQ2NfO!|^]P!|^%NQ1|fN!|^BR!|^qS!|^X!xC2N!xC+M!xC/O!xC$N!xC+N!xC/O!sV$N!xC5O!x2+O!xC3O!xCAQ!xCG!tl+P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!z/MUQ2NfS!z/]T!z/%RQ1|fR!z/BV!z/qW!z/Y!wy$R!wy$Q!wy+R!wy/!z?%R!wy5S!wh+S!wy3S!wyAU!wyE!tW%S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!yPMYQ2NfW!yP]X!yP%VQ1|fV!yPBZ!yPq[!yPYvfU!wd/W!wd$V!wd5W!wS+W!wd3W!wdAY!wdC!tK+X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!y/M]Q2Nf[!y/]\!y/%ZQ1|fZ!y/B^!y/q_!y/Y!wX$Z!wX$Y!wX5[!wG+[!wX3[!wXA]!wXA!t62\!s}+\!t63\!t6A^!t6>!xfMaQ2Nf_!xf]`!xf%^Q1|f^!xfBb!xfqc!xfY!wC-^!w2+_!wC3_!wCAa!wC?!sh%`!sy3`!syAb!sy<!x<MeQ2Nfc!x<]d!x<%bQ1|fb!x<Bf!x<qg!x<Yyfb!w-3c!w-Ae!w-=!sf%d!sfAf!sf:!wlMiQ2Nfg!wl]h!wl%fQ1|ff!wlBj!wlqk!wl[f!vsAi!vs:fV!#_ROifhQ2AfgO1Q2B!s,%C!s,%Dfg!#_R%g011ES31Q22fig012NS32!ti&!#kO%g013\S33g014;S34!s8$4ZS35!vw$Afh!#{j$162S36!s:/O7Q1yQ!t',7JS37!t''MQ33!s%$4O1O1S38Q!sw&B!sc%Q!sr&B!sr98VS39!sr-!se+C!se1C!se-g019bS3:!sj$Q!#ol&!v[&1SQ2D!sS$6!sQ%<?S3;!sQ$!sH$!sD'4!sD%=NS3<!sA23!sA%?1S3=!wmMjfi!sg'<g01@MS3>!sK$!vf&!uy&!uA&!sQ'5!y|/!||MnQ2Nfl!||]m!||%kQ1|fk!||Bo!||qp!||X!yH%kQ!{<3!z9'!yM'Afj!yM/!s5&!z4/lQ!z{0!zn-k!zn1k!s`6!zi:!s`0C!s`0!zd$l!zd9k!zd&Q!z_%l!zD+k!z_&Q3<!s<23!s<$!zUNmfl!sb'<Q!zP-k!zP%!s,$!u$$!sL'!zP1!us+m!vU<l!vU1l!vU3m!vU<!s`0C!s`0!vU$m!vU9l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!}}WrQ2Nfp!}}]q!}}%oQ1|fo!}}Bs!}}qt!}}^o!yb<n!yb1n!yb3p!yb<o!yb1o!yb3p!yb9o!yb1p!yL+o!yb-!s<1!ybTqf!sb+!yb0o!yb%!s,$!u$$!sL'5!}77q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0p!uq%!s,$!u$$!sL'5!|SUvQ2Nft!|S]u!|S%sQ1|fs!|SBw!|Sqx!|S^s!x~<r!x~1r!x~3t!x~9s!x~1t!xh+s!x~-!s<1!x~Tuft!sb'!x~0s!x~%!s,$C!s,%!sL%5!{o0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$C!s,%!sL%5!{3SzQ2Nfx!{3]y!{3%wQ1|fw!{3B{!{3q|!{3Y!xB$w!xB9v!xB1x!x++w!xB-!s<1!xBTyfx!sb'!xB0w!xB%!s,$C!s,%!sL%5!zO-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$C!s,%!sL%5!z#Q~Q2Nf|!z#]}!z#%{Q1|f{!z#Ap+01@!z&pp+01A!z,Y!wx${!wb+z!wx-|!s<+{!wxW}f|!sb'!wx0{!wx%!s,$C!s,%!sL%5!y]+<f}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$C!s,%!sL%5!yBNp+01CQ2N!w<$!yH\p+01B!yK$!x~$Q1|!s-$!yQED!yQtE!yQY<!u#$!wo+~!woV!u{$!vf&D!uv'!wx/!s:&Q2B!s0+C!s0+!sX+5!yN&!tGQ!so$B!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!yKPG!yK&E!yK`F!yK+D!yK&D!yKEH!yKtI!yKY!wiQE!u]%!w7%C!wi$1yg01AfS3?!sG$O1Q1y!sz&!s6+Q2xg01CDS3@!t1@!t#&DO1O8!vy$!si%!#h3%!wq%!$e~'EO2S3AQ!sF%!#c`/!xJ$!#rp@!yo1E!yo+E!yo+E!yo+E!yoTK!yo&I!yo`J!yo+H!yo&H!yoEL!yotM!yoU!sR%f0Q!y'%G!y'2H!y''Q!x~IG!x~'I!sd%!x~-HQ!xq=J!#xcB!t`,I!t`RH!t`'!}1%!t`/I!t`>K!#tp>!zQ1I!zQ+I!zQ+I!zQ+I!zQTO!zQ&M!zQ`N!zQ+L!zQ&L!zQEP!zQtQ!zQ]!xb,K!xbRK!xb'!sd$L!xb/L!xb>N!#zTB!tNKL!tN'!x6%!tN/M!tN>O!#vy<!z01M!z0+M!z0+M!z0+M!z0TS!z0&Q!z0`R!z0+P!z0&P!z0ET!z0tU!#5[]!xPLN!xP'P!x#$!xP/P!xP>R!#|KA!wK%!sf=S!#|K:!y61Q!y6+Q!y6+Q!y6+Q!y6TW!y6&U!y6`V!y6+T!y6&T!y6EX!y6tY!y6_!wh$S!wh>V!whIT!wh+T!wh+T!wh+TO1O5g01E:!w#C!%&X'ra!w4/,2HH!vv%1yQ1zQ1E!sD$O2Q1z!sN&!$yh'hO1S3BO2S3CO2S3DO2S3E!sa-{p,1SO2S3F!$n9$p,!%%#2!$q>74O1S3GO1S3HO1S3I!$jq33JO2S3KQ!tE%LO2S3M!tE'}Q1{!#wG'!u+$Q1Z!#wX+2<Q1M!$[O,2S3NO2!sp$O2S3O!u4/!#m7'!sm,!#mH&!s[0P!s[19!s[39!tJ1G!tJ-Q!sm-R!sm0!$'[&!sm+!$'l-!s[,S!s[1!$p[&2S3T!s^'!s:&!w?4eO1S3UO1S3VO1S3W!vy%X!t'&S3YO2S3Z!t-/g01F\S3[!y]$!uX/!s8'!t>$Xg01HHS3\Q2Eg01HhQ2D!ui'!th$]O1S3^g01JI!sA/S3_O2S3`O2S3a!uW+b!tL/KlS3c!tL-}!tL$!s8'!#hK$g01M7!tA3dO2S3e!s{+fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3m!#R<%EQ3m!#5HO\!#5H%Z!#5H_[!#5H'Y!#5H%Y!#5HD]!#5Hs^!#P~X!vS$1yQ3MQ3l!v\P`!v\&^!v\`_!v\+]!v\&]!v\Ea!v\tb!v\Y!vS$1yQ3OQ3k!v\Pd!v\&b!v\`c!v\+a!v\&a!v\Ee!v\tf!v\Y!vS$1yQ3PQ3j!v\Ph!v\&f!v\`g!v\+e!v\&e!v\Ei!v\tj!v\Y!vS$1yQ3RQ3i!v\Pl!v\&j!v\`k!v\+i!v\&i!v\Em!v\tn!v\Y!vS$1yQ3SQ3h!v\O20!v\&n!v\`o!v\+m!v\&m!v\D21!v\s22!v\Y!vS$1yQ3ZQ3g!v\P4!v\%22!v\_23!v\'21!v\%21!v\E5!v\t6!v\Y!vS$1yQ3bQ3f!v\P8!v\&6!v\`7!v\+5!v\&5!v\E9!v\t:!v\YbQ3fg01NVp!#MMczQ1{Q1F!#GD%FQ1EO2O2g01P1!t'i!sN'O2S3nQ1z!s6'Q1L!#MS%oO2S3p!tC$QP!tC]A!tC'g01RmS3qQ3A!#Oo71Q!#Ni$rO1S3sO2S3tO2S3u!tP$TG!tPUZQ1V!s+$!#Kz$;O1S3vO1S3w!%IN<!s%%\!#P2&xO1S3y!#PF0zO2O2S3{Q1V!uV&S3|!#oC$UjS3}!#n6'3{O2S3~!s-%40!|f$}p,1Sg01WBS41O2S4!#J?$}!#Pk+3NO2S43!s='!#P;-S44!s='!#Ou&3QO2S45!s=&!#OE/S46!s='!#N|%g01XLS47O2S48!sm$!#N2'3`O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4!sz$@Q1yQ40Q4?!~}P@!~}&>!~}W!w2%+02?!~}+=!~}&!%F1G!sf$f0O8S4AQ!#3I7A!#3IsB!#3IW!vw%1yQ42Q4>!w$PD!w$&B!w$`C!w$+A!w$&!%<c,!v\;E!v\tF!v\Y!vS$1yQ43Q4=!v\PH!v\&F!v\`G!v\+E!v\&E!v\EI!v\t!%:DX!vS%1yQ44Q4<!v\PL!v\&J!v\`K!v\+I!v\&I!v\EM!v\t!%9;X!vS%1yQ45Q4;!v\PP!v\&N!v\`O!v\+M!v\&M!v\EQ!v\tR!v\Y!vS$1yQ46Q4:!v\PT!v\&R!v\`S!v\+Q!v\&Q!v\EU!v\tV!v\Y!vS$1yQ48Q49!v\PX!v\&V!v\`W!v\+U!v\&U!v\EY!v\tZ!v\Y8Q49!y`%!#?%A!ua$!%C3%1YZS4B!va$O!%Bv$1[8S4C!uS&!%'o$4!$B1%!s=,!#Cn/!sB47!sB>!#Cx,!sB3!#C}-!sB4!#l$&47!sB%2EQ2EQ1z!#D'+f1O2S4D!#kN$f2!s5%EQ3aO2S4F!#ot$f2O2S4Gg01\LS4H!t,&]f4f3O4!w7%S4I!w@+000i274len'!wN$7i282P!s2%!v^&]_S4J!tu+1WQ1Q!w+%O2S4!%CU$g01_6S4L!w+,!u4-c!u40MQ1zQ4EQ3eO2S4NQ!tZ1!tR%!tL/`YS4O!wX53!v\$O!vu5!s?0!#G]/3!#s5&dO2S4P!sK&Y!#mh-d!zR'!zL3!s$,!}kP]!}k&[!}k`\!}k+Z!}k&Z!}kE^!}kt!%1VX!}1%Z!y'%!{U+[!}+9[!}+>[!}+>[!}+>[!}+>[!}+;4DQ4FQ4GQ!|P+`!|P1Q!zt>Q!|=+[Q1WQ!|2&Q!|,%[!|,/4MQ4NQ!ssBO!v85!{K-[!{d;[!{d3!{Y+\!{YS!vQ/\!x$9\!x$>\!x$>\!x$>\!x$>\!x$Ma!x$1R!x$H\!x$5\!x$6R!x$E\!x$;\!x$;\!x$<]!x$P!#4YOa!#4Y%_!#4Y_`!#4Y'^!#4Y%^!#4YDb!#4Ys!%9IX!ys+^!{J9_!{J>_!{J>_!{J>_!{J>_!{JMd!{J1S!{JH_!{J5_!{J6S!{JE_!{J;_!{J;_!{J<`!{JQ!vO/`!wg>`!wg>`!wg>`!wg>`!wgMe!wg1T!wgH`!wg5`!wg6T!wgE`!wg;`!wg;`!wg<a!wgN!#41Oe!#41%c!#41_d!#41'b!#41%b!#41Df!#41sg!#41`b!{1>c!{1>c!{1>c!{1>c!{1Mh!{11U!{1Hc!{15c!{16U!{1Ec!{1;c!{1;c!{1<d!{1O!vM/d!wI>d!wI>d!wI>d!wIMi!wI1V!wIHd!wI5d!wI6V!wIEd!wI;d!wI;d!wI<e!wIL!#3ROi!#3R%g!#3R_h!#3R'f!#3R%f!#3RDj!#3Rsk!#3R`f!zk>g!zk>g!zk>g!zkMl!zk1W!zkHg!zk5g!zk6W!zkEg!zk;g!zk;g!zk<h!zkM!vK/h!w'>h!w'>h!w'Mm!w'1X!w'Hh!w'5h!w'6X!w'Eh!w';h!w';h!w'<i!w'J!~nPm!~n&k!~n`l!~n+j!~n&j!~nEn!~nto!~naj!zM>k!zM>k!zML30!zM1Y!zMHk!zM5k!zM6Y!zMEk!zM;k!zM;k!zM<l!zMK!vI/l!ve>l!veM1!ve1Z!veHl!ve5l!ve6Z!veEl!ve;l!ve;l!ve<m!veH!~2O31!~2&o!~2_30!~2+n!~2&n!~2D32!~2s33!~2an!z/>o!z/M4!z/1[!z/Ho!z/5o!z/6[!z/Eo!z/;o!z/;o!z/;30!z/I!vG-30!vGM5!vG1\!vGG30!vG430!vG6\!vGD30!vG:30!vG:30!vG<1!vGF!}NP5!}N%33!}N`4!}N'32!}N%32!}NE6!}Nt7!}N`32!yiM8!yi1]!yiH3!yi53!yi6]!yiE3!yi;3!yi;3!yi<4!yiFg01b4!#3}&g01cUg01d0!s8'!}Q$g01eI!s83f^!s\-giQ2mg01iFS4^g01jPg01kZQ1<g01l@O2O1Q2nQ4^O1O3!vD$g01mT!sw%1g01o4!s2&!td%fIO3!uZ%!yj+4g021[S4_!%le&!s%/8O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eg0232S4fO5!sv-Q4fQ!sA$4IS4g!%:x&!sF+5Q4_Q4eQ!s\15!s\%Q4gO!$vRO3:!}D&8!}D`9!}D+7!}D&7!}DE;!}Dt<!}DX!t_+7!vy88!vy-!w1%!&x~5!u{$!}w&!s_':Q1ZQ1WQ1LQ1TO1S4hO2S4iQ4e!$N3'5!sW9_O2S4j!sO$1S!sK;!$L%&!$u&$S4kO1O2S4lQ4e!$uu624O1S4mO1S4nO1S4oO1S4pO2S4q!t0:3wO2S4r!sv:12Q3GO1S4!$p~$4t!s,%uO2S4v!u&=3WO1S4!t$$x!t$44o!$pr%4y!sh>x!sI%z!se$`!sO=4m!sO%{!sO$L!$x`&!s%M!&x{?!s$%S4|!wfC12!&x=,O2S4}!vp81Q!vh%!sL'~!ux>yO1S50O2S51!sr-!s8%2!t^>9O1S53O2S54!v2'eO1S55!sZ;YO2S56!sR$b!s~>UO1S57O2S58!t^%Q1[Q4~!&iV$59!&iV$5:!vHG1!'+P%!v#+5;!sy,52!sy&<!sy&=!zy;XO2S5>!w/:!s+%23O1S5?O1S5@!t>/A!tuGf!xk$5B!s,%CO2S5D!#7\$5\S5EQ5Ag026:S5F!&yl$2S5G!zh>n!sI%H!|z;!u&$!&t%0O2S5I!ty>;O1S5JO2S5KQ4eQ5EQ5IQ!t]-L!u]F!&{f,2S5M!vm;!tl$4kO1S5N!to1O!t3F!wD%S5P!s['Q!#3x<!t-3R!t-=!sv$2S5S!st=11!u+$!sy1T!sy:4pO2S5U!|~/!xe$V!xE>t!sy%W!s[-!zX%X!#9W-!v3/S!sX%Y!sX-4hO2S5Z!%y}0!s$A!#>@O?!#>@%=!#>@_>!#>@'<!#>@%<O!#>@C!%^Bs3A!#>@`<Q!#=6>=Q!#=':=Q!#<f$!#<:3=Q!#</$!#;Y3=Q!#;F$!#;03=Q!#:x9=Q!#:h$!#9h3=Q!#9I$!#9%3=Q!#8n$!#8b3=Q!#8O$!#8G3=Q!#8<9=Q!#8%$!#7k3=Q!#7G$!#713=Q!#6~$!#6N3=Q5D!s?$G!s?5H!s?$I!s?5!#4r$L!s?5M!s?$O!s?5Q!s?$R!s?5!~o$!~E4=Q!~:%!~-4=Q!}v%!}j1=Q!}Z%!}NR!t#/>!yd<>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd;>!yd8>!ydV!#82O!%h{%3A!#82_!%h{'3!%h{%3@!#82D!%h{s3E!#82`@!}-<A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-;A!}-8A!}-W!s}/B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH;B!yH8B!yHT!#7NO!%r~%3E!#7N_!%r~'3!%r~%3D!#7ND!%r~s3I!#7N`D!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j;E!|j8E!|jU!s{/F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,;F!y,8F!y,R!#6oO!%{~%3I!#6o_!%{~'3!%{~%3H!#6oD!%{~s3M!#6o`H!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O;I!|O8I!|OS!sy/J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj;J!xj8J!xjP!#69O!&'f%3M!#69_!&'f'3!&'f%3L!#69D!&'fs3Q!#69`L!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|4;M!|48M!|4Q!sw/N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO;N!xO8N!xON!#5[O!&39%3Q!#5[_!&39'3!&39%3P!#5[D!&39s3U!#5[`P!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q;Q!{q8Q!{qO!su/R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x4;R!x48R!x4L!#4}O!&;$%3U!#4}_!&;$'3!&;$%3T!#4}D!&;$s3Y!#4}`T!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V;U!{V8U!{VM!ss/V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq;V!wq8V!wqJ!#4GO[!#4G%Y!#4G_Z!#4G'X!#4G%X!#4GD\!#4Gs]!#4G`X!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;;Y!{;8Y!{;K!sq/Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV;Z!wV8Z!wVH!#3iO_!#3i%]!#3i_^!#3i'\!#3i%\!#3iD`!#3isa!#3i`\!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx;]!zx8]!zxI!so/^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;;^!w;8^!w;F!#33Oc!#33%a!#33_b!#33'`!#33%`!#33Dd!#33se!#33``!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z];a!z]8a!z]G!sm/b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx;b!vx8b!vxD!~UPg!~U&e!~U`f!~U+d!~U&d!~UEh!~Uti!~Uad!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB;e!zB8e!zBE!sk/f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v];f!v]8f!v]B!}wPk!}w&i!}w`j!}w+h!}w&h!}wEl!}wtm!}wah!z#;i!z#;i!z#;i!z#;i!z#;i!z#;i!z#;i!z#;i!z#;i!z#;i!z#8i!z#C!si/j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB;j!vB8j!vB@!}APo!}A&m!}A`n!}A+l!}A&l!}AD40!}As41!}Aal!yd;m!yd;m!yd;m!yd;m!yd;m!yd;m!yd;m!yd;m!yd;m!yd8m!ydA!sg/n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#;n!v#8n!v#>!|cO43!|c%41!|c_42!|c'40!|c%40!|cE4!|ct5!|c`40!yI:41!yI:41!yI:41!yI:41!yI:41!yI:41!yI:41!yI:41!yI741!yI?!se/2!ud;2!ud;2!ud;2!ud;2!ud;2!ud;2!ud;2!ud82!ud<!|,P7!|,&5!|,`6!|,+4!|,&4!|,E8!|,t9!|,a4!y-;5!y-;5!y-;5!y-;5!y-;5!y-;5!y-;5!y-85!y-=!sc/6!uI;6!uI;6!uI;6!uI;6!uI;6!uI;6!uI86!uI:!{OP;!{O&9!{O`:!{O+8!{O&8!{OE<!{Ot=!{Oa8!xk;9!xk;9!xk;9!xk;9!xk;9!xk;9!xk89!xk;!sa/:!u-;:!u-;:!u-;:!u-;:!u-;:!u-8:!u-8!zqP!%>F%4!%>F_4!%>F'4!%>F%4!%>FD4!%>Fs4!%>F`4<!xP;!%9h:4!%9h:4!%9h:4!%9h:4!%9h74!%9h8!s_0!%4o:4!%4o:4!%4o:4!%4o:4!%4o74!%4o6!z;P!%4O%4!%4O_4!%4O'4!%4O%4!%4OD4!%4Os4!%4O`4@!x5;!%/v:4!%/v:4!%/v:4!%/v74!%/v6!s]0!%&~:4!%&~:4!%&~:4!%&~74!%&~4!y]P!%&^%4!%&^_4!%&^'4!%&^%4!%&^D4!%&^s4!%&^`4D!wr;!$~-:4!$~-:4!$~-74!$~-4!s[0!$y6:4!$y6:4!$y674!$y62!y#P!$xn%4!$xn_4!$xn'4!$xn%4!$xnD4!$xns4!$xn`4H!wW;!$t>:4!$t>74!$t>2!sY0!$oF:4!$oF74!$oF0!xIP!$n~%4!$n~_4!$n~'4!$n~%4!$n~D4!$n~s4!$n~`4L!w<;!$jN74!$jN0!sW0!$eV74!$eV-!wkP!$e6%4!$e6_4!$e6'4!$e6%4!$e6D4!$e6s4!$e6`4P!vy8!$`^-g026X!v+'g0282!vEC!'@<3!vR%!'C'$O!,?a%g029MS5!,V2%YO2S5\Q1{O3g029m!sp&3HWF!xz%1z!%dW+3v!%es$]O!,EH-2Q1z!s5,!%e,3!%f%$!,l^%O1S5^!s,%_!w{$2g02;B!tD;3O!,AY-2Q1}!s5,!'Ck%!%o$$`!sq&<W!sq8{Q3_!se%3_!'DK,:O1S5aO2S5bO2S5c!si$=k!w,^Q34!+da&g02?IS5dg02@4S5e!sA-!tY%1{!uZ'O2S5fg02@LS5g!zx&5eQ2XQ1}g02APS5hQ34Q1{g02B2S5iQ2EQ1{O2S5j!+ey'!vO'!sD&!t%,kO<g02BLS5lQ3]O1S5m!v4'^O2S5ng02EJS5oQ!,mP&5p!'JK&q!xM%1{!s?&q!s4'rO2!{a+000S5rg02C1!yl-sQ!'pl%{!s7$!s1&5\O2S5t!sb1ug02CbS5v!w`$!wS$w!vA'MO2S5x!so'b!vZ,!t^$y!so1z!sN'!s\${g02DJS5|g02DfS5}!t,%f1O3pB0000i292Ha!}U$9S5~Q5{Q5|Q5q!~3-9S60Q!tg%3BO2S61Q!t\+3B!t\+3C!v-262!st'!tD$3B!tD,!t>&63!sH&!ss&!sh/!sF$4!tF&!za$65!tF,5a!tF+5b!tF36!tF05a!tF57!tF0!sh0!sF$8!uf'sO2S69!uf-s!uf,t!tF3:!uf1s!tF5;!uf1t!tF3<!uf'3O2S6=!uf-3!uf,`!tF3>!uf13!tF5?!uf1`!tF3@!tF&1~O2S6A!tF,1~!tF+20!tF3B!tF01~!tF5C!tF0!sh0!sF$DQ5o!%zd'6E!tn'2O2Q!|v+5<!tF3FQ5o!%|='6G!sN&4~!s\09!s\3HQ5oQ1`!s\&I!uW'`O2S6J!s_,1d!s_3KQ2ng02F;S6LO1g02FgS6MQ!s3&GGS6NQ2E!s3%eS6O!s3'HCS6Pg02HgS6Q!s;'IRS6Rg02J1S6SQ6Sg02JQS6Tg02K1S6U!#:=$K\S6V!#58'6Wg02L?S6XQ!s<&!#50'6YO4g02LfS6ZO7g02MFQ!t;&Q6TO2S6[g02Mhf0f2Q5iQ2kg02NZS6\O2S6]Q1I!s9%O:f0f2O2Q6\O3dg02Of!tM%f1O3O4S6^i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5ff0i2=7__arith!s<$=i2>8__sat209!s8$>i2?!s8&10!s8$?i2@!s8'1!s8$@i2A!s8'2!s8$Ai2B!s8'3!s8$Bi2C!s8'4!s8$Ci2D!s8'5!s8$Di2E!s8'6!s8$Ei2F!s8'7!s8$Fi2G!s8'8!s8$Gi2H!s8'!u&%Hi2I!s8&2!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O4cstr!s4$OO4Q5dQ5e!+z3+3Q4eO1S6!#=s%!#;H&1uO2S6`Q!#<;3Q5h!#;u4kQ6_Q1u!#;~&uO2O<Q5mQ5nQ5pQ5rQ5sQ5uQ5wQ5zQ5~Q60Q61Q62Q63Q64Q65Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ!|o$!|]$Q!|e&Q!|`&Q!|[&Q6P!{<,RQ!|G$Q6TQ!|=$Q6YQ!|$,uO2O4Q6ZO7Q6[Q6^!vV$:!s+$;!s+$<Q6`f!w}%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OO4O@g02PEg02QRS6ag02QnS6bQ2EQ2EO2S6cQ34g02RNQ3{!#BT$2sp!#BY0O6S6dg02SgS6e!s`%Q1{Q1{O4S6fO4Q6aQ6c!xP+6dQ6fO4O2Q3|Q!'\RY4!';]%4!';]_4!';]'4!';]%4!';]D4!';]s4!';]Y!'\-[4!'1`%4!'1`_4!'1`'4!'1`%4!'1`D4!'1`s4!'1`Y!'\-[4!'$3%4!'$3_4!'$3'4!'$3%4!'$3D4!'$3s4!'$3Y!'\-[4!&w=%4!&w=_4!&w='4!&w=%4!&w=D4!&w=s4!&w=Y!'\-[4!&o'%4!&o'_4!&o''4!&o'%4!&o'D4!&o's4!&o'Y!'\-[5!&gU%4!&gU_5!&gU'4!&gU%4!&gUD5!&gUs5!&gUY!'\-[5!&`c%5!&`c_5!&`c'5!&`c%5!&`cD5!&`cs5!&`cY8Q49g02Xb!uA$!uc++053p+04U!#al,54Q1qQ4!+:q%53!+M?$4WK!vj$!sa/4p+04V!sa/5!&FL'{O2S6gQ4e!&a|'!sl$Xe!v8'!s>+!w8&1S!+NX$55O1p+03nO7!vf-Q!+Ho-4wO2!&04'g02f<Q2EQ6gQ2E!vM$?Q6M!,xL$6hO1S6ig02ieS6j!st&8Q1Pf0O1Q4eO4g02jkS6kQ6hg04Z4S6l!u+02O2S6mO3i2P1z!vq$Pf1p,1Sg04[1S6n!tU$1O6Q1IQ6iQ!t4+7!-<,'!t6$Q6mO3g02mmS6og02nNS6pg02o\S6q!tg'g030hS6rp+05:g0322S6s!yh$mQ2E!vC%m!u]$W!s9'!+%I%!s=&!wy$7O1!s6&!vQ+2nQ2EO1O3S6t!-:b&g032OS6u!s0$3\S6vg034eS6wO4S6xO3S6yg035oS6zg03:gS6{g038KS6|g037=S6}!&b76!s%U6_O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7Fg039YS7GQ!xZ%S7H!#ag$7IQ1k!tl$4O1Q7GQ1{O1O4S7JQ2mQ6pg03<5Q2pg03=C!sF'!sN/K!sN%Q6zQ6{Q6|Q7F!sE$_!#f-$!t2$L!t2:M!sb&!sk/7FQ1pQ4aQ!w:/!u;%NO1S7OO1S7PO1S7QO4S7R!tM-}Q!sI%SQ1_Q4eQ7FO4S7T!u?'4[Rg03fmS7UQ6{!t7$!tl$VQ1kQ1!&]1$!-V:$7WO3S7XQ7U!sL${Q4uO3S7YO2S7Z!ty-V!uN:[!uN:{Q4e!uN&!u9%\O1S7]O4S7^Q2nQ6p!zx$7_O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eO3S7fO3S7gg03J[S7h!|e'!|G$3JQ1qp+02J!#T=~!#T=2p-0!}?$!#TC0g02[WS7iQ2Ef!z5$jQ!#^&+\5S7k!#TR6g02\YS7l!#Tn8!#U,?Wg02^CS7mg02^jS7nQ2EQ13O2S7o!#U:%S7pg03L7S7q!sp7f3O6S7rO7S7sQ2}Q6SO1Q7pO8!#Ur:i2Q4__x1pB012Qi2R4__p!s4%RS7t!v7&!#pa&f0O2S7u!v+%v!s:&!s3$w!#;2,Q!s+$RS7xf0Q3!-0Y$+03^O!#[L$!#W'~!#W'3S7y!#Zv~!#ZvqW!#Zv+3JO2S7z!#ZyB!#k`%JO2!#[%~!#[%:S7{!v|1!#jr$LQ5BO1S7|O2!#jw+!s4$!#q}%aQ1M!s7$S7}!#hK0!#k#/7|!#k#2!#j|/!sb0!sC$!#3+~6Kp-0!s%%Q2E!#3573L[S7~!x8$!xe%f1Q!s6%!s+&iQ2Ef2O2S80f2!sK'O4S81!s5/O4!yE+!#3i:3M9S82!ya8!#4$9!#3694O6S83!zU@g03CeS84!u8$oQ7zO3S85Q7m!#b`&kO2S86!zh&O7!tPR5O6S87!|#A!t=$g02]`S88!v~$!tH%MO2S89Q10Q3rO1O3S8:!tU+O7!#5W+k!vHO!}YA!#nM'2!s%O!&s?Q5!-_Z=!s$IS8;O2S8<!vV$3M]S8=!x-$!#9I$\O2S8>Q!xB%!uI&VO2S8?!s:03wO2!s1'zO2O3O3S8@O3S8A!#:,&8B!xF;6O6S8C!wL-!xPEQ!xK%!x@%5B!'&1%!x=$8!#:a<!#:Y&S4__x!#Mf$S!#:_$i2T4__p!s:%Ti2U4__p3!s4$U!~'2g03N@S8DQ1yf!+lw%f0!#7'$8!{I%O2Q1yf3Q1zQ8EQ3t!#O,$!#;a%8;Q1Qf2Q3{O!~=$Ff5!$%4%Zf2!sm$Q!#5@2!#;q,S!#;w$!s+$T!s+$Uf0Q3uQ1zQ3qp!+s}$8GQ3F!#j?&Sp+03<p+03DO!#q~$!#8F~!#8F,i2V!#qf&!#sX$Vi2W!s8'!tX%W!s+$OS8H!#<h~!#<h4!#773Q!#C7+!~JX7o!zR$!#5O&!|6&pO2S8IO3S8J!{k+K!{CBJQ6XQ85!#5y+!{1@Q!#BP&f0!zE%!tB%LO2S8MQ1}Q8LQ8E!#VC$112Qf0!#Qx$!sj$!#rA~!#rA4:Q2HQ6hQ6h!u$$!#Sb09!-h:$g03IQS8NQ!#S8$;Q!#S3U8O1Q!#Rr+Q6uO3Q6vQ6wO4S8OQ7IO2!}[%!,t+'O4Q6kQ6hf0O2S8P!$:h,kMS8Qf0O1Q8NQ8O!#Lj'2O3S8RO2i2X2bs!wQ$XO2eQ!#UO+Q6xQ7JO4eQ6oQ6pQ6yQ7KQ7fQ5j!t+%Q8N!sJ$!sx'S8SQ8SO3!sk4KO4eS8T!sn-MQ7eQ!#L{5`!#L{$7yQ7{Q!|a~!|a~!|aD_O2S8UO3S8V!|a+W!|aBV!|ab!tB$XO2S8Y!|a$X!|a~!|at!zx'L!{]7!{S$8R!#b9%!{%7M!{%4dQ!zK0RQ7cg03BQS8Z!#_u+!#bN,7O1!s0,f3g02g6S8[Q!#]t0E!{|&!}z+f0O!#<m$P!{-~!{-S!zoBg03DHS8\Q!#T2'!z%AS8]!up+f0!uh%1!s>$^f!%&k%5JO1!yr~!yr<Q5[!x-/aQ1MQ2<Q1YQ2XQ4aO1S8!{}$`O2S8aO2g03DoS8b!s[-8aQ5d!#Uf'!s?,O2S8cQ1}!sQ0O2S8d!#AZ$!sC3!tK0>O2S8eO2S8fO2S8g!tH$ERS8hQ8cQ8d!s+$gg03F;S8i!s4$cQ5ip-0Q8cO2O3Q5g!xS$EQ1}!w=$!wQ$6!s4%!#Cd$FaS8jQ1}f1f0O2O1i2Y1y!sM$Y!sS%S8k!{C7!$2A&!u_,Q8aQ8fg03G?S8l!tF&!s%/1a!tR/!s19!sJ$Q2E!t,%g03GeS8m!t|+HHS8nQ1a!t|&4O2i2Z1m!sc$Zi2[1n!s1$[S8oQ1MQ1M!tu'MO2S8pQ8`Q8eQ!tl82<!tlE!sJ$!tl+Q!tg'Q8nQ2<!tb,!t]%!tX'qQ1YQ1Y!tX'YO2S8rQ8_Q2>g03HlS8s!#q0&!s%%X!s%$!tO9U!sm&2Xf0O1!t9&6S8tQ4aQ2>!sD'>O2O<OBOBO<O6!#3Ze!#Wg$8e!#W_-!s4$!#W_$8f!#WT=8e!#WT?!sb0129!#<vl!#R<O7p!#=8C6X!#NG/1g!#NG,S8u!#S_-!t2l:!#OS-7!#OSB!yw$yQ7uQ1}f0Q20O2S8v!#3p$7w!~D$Q5b!#=e%!#N&'!#6}'LO1p+05CO!$?O$!#7&~!#7&2V!s+$!#M9%O4O3O6O8!#>0MFO2S8wQ1pO2O1Q4a!#>-&!#EU%!#FV/QO2O3!#>E=R!#>E0TQ7bQ!#>-,!'$s'!#P~%1hQ8[!#I&'!#;$%p,1S!#=l~!#=l=8]Q8^!#C/~!#C/@Q!$^M&!#<51eO1S8xO2S8yO2S8zO2Q8!-Ob$8z!#<&%3FQ1}!s9&O2S8{!zx%!s=,!sz/!#6G$|O2S8}O2S8~O2Q8hQ3FQ8{!s+$~Q8iQ3FQ3F!#;Z%3F!#;ZA8k!xE'!#6F$!va$2Q8zQ8}Q!#:q^!#:+'8pQ8yQ8|!#9y_!#9H'8rQ8x!s/$!#98L8tQ4e!sc%O<S90OBOBS91!#8vi!zd;!#96%|O2S9!#99-!#ir+8!#[M1S93!#9<0!#ij3S94!#9?0!#im1S95!#9&~!#9&E!#`K41hO1O3S9!#g<&S97O7S98!#90r<O3S99!#9-'S9:!#91M!#`W$CO2S9;O2S9<!#95-!$gP%JO2S9=O2O2S9>!#9C0!#5m%3`!#9=~!#9=ySO2Q1_!#9:$e!#9:8w!#92?T!#920ZQ7a!#8l08!+fE%Q2bQ7WO2S9?f0!#dB$4vQ2c!$4r'Pg04\`!#4?'4v!s,%!$g<$41fI!#XA~!#XA~!#XA/!#}W+9@!{IH!#X$Uf0O2S9A!#AJ$!#Wt~!#WtLS9B!tl%!xN'O2S9C!#;,'!'V^%1O2S9DO2O2e!x]~!x]U9@!wBE9A!w&~!w&HQ9Ce!#YE~!#YEn!#a014uO2O3S9EQ7m!{Y,!{WF!#qV%4uO2!{P$!wJ~!wJI!#5,$9DO2eO<Q6gQ!$>q,!#5a'!#gD%VO2S9FQ7WO2!s<-FO2S9GQ1{!#s]$!sW$9G!uY%1ZQ9F!#t4%!#735Z!#730[Q7`!#gq4!#:M%!#gr-9B!#bLOV!#bLX[!#bL3_!#bL0!$8M'!#980!tg>:Q1Pf1!#:[<!$C^'!#:a,!#9c$!#LO,!#4&$!$D3+!s/+f0!tW%!s@-!#cP&!sI,!#La~!#LaB!uV,!#a{~!#a{=!v7+!#LM%!s7/!#LR&TQ1}!sO1S9H!#LW%!sB2}O2S9I!#LF%TQ9H!s+$IQ8iQ3TQ3T!#LF&T!#LFC!x;5!#[p&!$I`'!#LU%!#J%~!x+$92Q93Q94Q!#Hm~!#HmH!#6s03X!ve$7mQ!#Hm,J!#Zt,!#GkQ!$%`$!,p8'9KO2Q!#GR2!wF+p+03L!#GW~!#GWO!#7N0!#5`Fw!#7G$!#G]<!#6%$]!#YqA^O4eg03[2S9L!#5]$O2O6!s$5g03[SS9M!sc/!$H,%JQ7gO3O4S9NeQ9Ng03\`!sq$!t8'9Q8OO3!sU'^!$He2!$Hw+!$IL&!$JL&Q!$Jw'!sS,!$Kt37J!$I'+!s$5S9Of0O4Q!u0+9Q8OQ9OO4S9PeQ9Pg03^4S9QQ!$XH$!$XE$<!/gN&!/n?$O2S9RQ!/~_$y!sO22aO2S9SQ1mO3S9T!sG6_O2S9UQ1tO3S9V!sG5!t9&u!t9+WQ1vO3S9X!sR<w!sR+YQ1xO3S9ZQ5|O2S9[O2S9\O2S9]O!uf$5Q9QQ9TQ9]p+054!s4$VQ9\p+053!s4$XQ9[p+052!s4$ZQ5|p+051Q1NO4!s$'!tX,9RQ1PQ!$%{'<!$%{V9O!$%{<9^Q7SO2!-Ln&!tC&S!tC&9^Q6|Q7LQ7G!/|P$9!v|$`!sW4U!sW1IQ!sO%a!sO4W!sO,7H!sD4Y!sD,9_!sD&5|O!$^;'S9beQ9beg03^OQ9^!xa&mQ6b!#pN$_]S9cO2S9dQ!$xD$9cQ1MQ7SO4Q2mQ!s=0YQ9`!s=6oQ9a!s=6uQ7H!s=6wQ9_O4Q2nQ9d!{y/S9eO3S9feQ9fQ9QQ!#`u0!$>ER!s%~!s%&5_O!$>XB9g!sIC!s$CS9hO1S9iO2S9j!$;J%!#yH'WO2S9kQ1}Q1WQ!sJ%lO2S9m!sM&3n!v]$!,`s+23O1S9nO2S9oO2S9p!sv1!{a$:O1O2S9q!#y{+:!%'U$9gO1S9rO2S9sO2S9t!t4'!#@10!tV%uO2S9v!~Q&wO2S9xO2S9yO!}z$3FQ9j!#D=~!#D=37tQ!$S&1a!$S&~!$S&:!$Y`~!$Y`H!#Ar]rQ!#by$z!$E>H!#Z<$!#B#$!y'%{!#Az'|!#AmB!s+$R!$Xb'f1Q!#bW$}!#bQ$!sv%~!$XX4f0Q3F!xQ~!xQEO!#:`$mQ9y!s/$kQ9l!xe~!xe~!xe%!#GV@@!#`@/Q7rO7S:0!y7I6WQ7mQ!$MD%oQ8?O3S:1!#`[&!y7QQ1zQ3{f0O!,L9$:!%M,'Qf1!$N/$:3!#{%0!yF,D!$Ia$+03e!~r~!~r~!~r~!~rE!#fPE!#MS'O7S:4!y3I:1Q6XQ!#39'!#36T1zf0!-<f&:5Q1}Q:3Q9i!xs:!yU$!xv$O2S:6!y$~!y$F!#3I%pQ9xQ9QQ3nQ9o!#;t~!#;t<p!%YE'+03F!|+~!|+~!|+~!|+h!#Vi%o!%DK'!$ZgJ!#<O/n!se,!|9Zo!#d|$}f1!st$!#6&8n!y#~!y#I!|'&tQ9w!s/$qQ9s!|'~!|'=!#GF'MO1Q20O2!s5,p+05D!|<~!|<~!|<~!|<E!$;8/!{bMr!{b^!$:j$!{[$r!#8j<!#M4'M!%$=$!xW~!xWI!{l&vQ5|Q9QQ3TQ9u!#8q~!#8q<Y!#c7/M!#Ml~!#Ml~!#Ml~!#MlB!#gx/!#M1VKO2Q!#L|:T!wf~!wfJO4!#`94!#Vs%g03`kS:7!#`;%=!#`;V:O!#`;<:8Q7EO2S:9!$8e$:9Q9iO2!#Y@1:7Q:8Q7NO2S::!sO&:!sO>OO2S:;!sO&;!#<k$!sO8PO2S:<!sO&<!#4X$!sO8\O2S:=!sO&=!tI'!#`W/:>eQ:>eg03b5Q:8!#`R&UQ2!uW$?Q6e!$=I%7EQ9iO4S:@Q2mQ!s@0N!s@&A!s@4OQ9nO4S:B!s@4PQ9rO4S:C!s@4\!st&DQ2nQ:?O1S:E!#`_,:FO2S:GeQ:GQ1NQ5|eQ5|eg03cD!x^&>!x^W;!x^=Q:!v&$HeQ:HQ9Qg03dSS:I!#jx%=!tD&?!tDW<!y|?JQ6eg03eaS:KQ2kQ7UQ!%;8$7WO3S:LQ2pO4S:MO4S:NQ1yQ!tb-!sc$Q!s^,L!s^,O!s^&PO4S:Q!s^?Y!sP&RO4S:S!t0BSQ1_Q57O3S:T!s^&UO4S:V!s^?X!sP&WO4S:X!t0BF!t0,YQ6\O4S:ZO4S:[!#aH$:!{U$]O2S:^O2S:_!#aM$!#<W%sO!$'[&1r!$+%$9=O2!#830!#8,,!#8?$!#83w!#865!%,:,!%,P&2Q81O4f1!%,<,:`!#8]C!s=9!#Y#F!#zB$!%#E$RO2S:aQ8IO3S:b!#Y}&!%&lA!t3G!$E8-!0j+&O3S:c!t24pO8S:dO8!%+2w!t[$:a!#ao&:eQ83!#DRJ!vM0oQ86O3S:f!#DX'S:g!#<YGS!#<_/2!%xW&1Zf1!$Us$!%x$+f2O2S:h!$K5%:i!$]Q%1yQ:hf3O!#]''Zf!$2=%!#EG%S:j!#=S3S!#=Y+!0Eb$1rfAp+03cO!%q5$!#=Y~!#=Y3g03QDS:k!&,Z':l!-y:%2EQ1cQ1{O3S:mO1S:n!s<'qQ1ZQ2<!sE$rO2Q5[!sd,o!%S{+S:pg03QeS:q!sF,rQ5!#;k-o!#;`%o!sE$!vU,sg03RLS:t!s`,uQ1}!t`&2S:v!sk$!s7$!sk%z!sk${!sk/wg03S3S:x!sk,yQ:m!u='r!uS$!sS'zg03SYS:{!sS,|!sS,:oQ1q!sS,}Q1r!s=&2EQ:k!x6%YO2S:~!v]-Y!v]%;0O1Q!$[1'!v['Y!0g#'YO2S;1O2Q5\!v\-;2Q:q!sG-!-,r&!&1K$yQ5tQ1}Q5\!s7$!uk+;4Q:t!s\-5!s\$!tW$2!vQ'Y!t7$Q1z!sd$!vQ/;6Q:x!sd-7Q;!0Rq&;1!vM/;8Q:{!sO-9!sO,5\p,1S!sP,:Q;1!s>%!s+$!#8;$!#I<Q!&,w%JO2S;;!&,w,JO!$Uj&9=O!$Uj0;<!&,w0J!$Uj3;=!$Uj/!sh0!sF$>!#9O:!%4g'!%?u3!s%/mQ6Lg03T?S;?g03OFS;@!#}1$OoS;AQ2EQ4dO2S;BQ!s?$Q!s:&cO2S;CQ!sS'TkS;D!s1%UT!va$!+~>';!sZ+bO2S;FO3S;G!s9'aO2S;H!#@d$g03NZS;I!s{+V5S;J!s1&^Q2!$n&%;K!sc&34O2S;LO3S;M!tk'D!s+$!t@+eO2S;NO3!sE'G!s/'HQ!t$$Q!ss,!&<+&S;OO3S;P!#BJ&g03PXS;QO2O2S;!$0?$LQ;R!#=3&!#Bn$!#=75!#=C66!%Ca%5O2O4f6!#=J,;Sf6!%D+/3O2S;T!sJ/O4f1!t&>2!s_&6O2S;U!t,1!t&+!tW-!t:-!vg$V!t^1W!#ME%!#?0Wg03WGS;X!#<bU!%+X$!xW$YQ8\Q6W!#;z&6S;Z!#l,IaQ8\!#<j$g03WkS;[!x[$Y!#@G%25O2S;\O3!s6&3HO2S;]!%?+,!#?5C!#@jX6XQ!#@R'S;^!$^dB!#?GE!u7%4mO2S;_!t$+`!%BK:8O6S;a!uX^!xBW:c!x74b!x7Jb!x7+Q!x2%:cQ7oO3S;cQ;_O3S;d!wzL!t8@;]!tr0!srC!%Mjg9O6S;e!tfA!ur%:a!%Me$;fQ7mQ!%MZ'S;g!%M]S:O6S;h!v'B!t5%!%M:&S;i!%M=F!v2h;O6S;j!v2G8AQ8@O3S;k!v22l!v2T<O6S;m!v2Bk!v22n!%PI]!%L|<=O6S;o!%L|K!$Ih07W!$Ih'!$jJ&S;pO8!s$/!#K:Fi2\4__x!$RX$\i2]4__x4!s4$]i2^4__x5!s4$^i2_4__x6!s4$_!#Kr%B012T!s+$Ui2`4__p!sb%`i2a4__p!sb%ai2b4__p!sb%b!#@=G;0g03XNS;!&M\%S;r!#CW$f3!#F0'f6O2f4!#Ez+!#IB-!#;c$sf8!#A|&Q:mQ!ss,t!#G:&Zf5Q1pO2!#Jb'f3O2f7O2S;u!s~+!tG%6Q1{O3Q!%Ox$;!#V9$f6!%Ox$;v!%Ox,<Q1zQ;v!%Ox+!sY%>!#Vl&Qf6!-q/$;w!s-&x!sd-?!sd$x!%P^87!%P^%fA!#Wc&f7!#Wb+!#EH-!s+D!#Og0\!s+$]!s+$^!s+$_!#P#$!s+$!%Q9%!s+$`!s+$!14;$b!%QK,Q3~O2S;!#Mb&!s4%zQ8G!$AU$fG!#L5$;{fAfGf!/Oq%2spfHfFfLfMfxp+03Jp+03Np+03RO!#Pd$!#Q6|Oi2c2r!%dS$ci2d2q!s2%di2e2H!&F9$ei2f2H!%Q}$fi2g2H!%RC$gi2h2H!#S$$hi2i2H!&EU$i!s+$3i2j1q!s1$ji2k2H!#j+$ki2l2H!$S1$li2m2H!$[4$mi2n2H!tK%ni2o1!u$%o!#i:%!#T{%Q8NQ:JQ7IO2S;|!yH+!yj$;|!xt,O2eg03h9S;}Q:JQ:LO2eQ2kp-0g03iDS;~!#_$%:MO3g03iaS<0!#_I,g03jkS<1!sL-S<2O4Q!sv%<2O2n010!s#$20101eQ:NeQ9QQ:QQ:_!#_H,l!#_H+d!#_H~!#_HV!#^y~!#^y$:aQ8UO3S<3!#?Q2!#]]/!#[ef_O2S<4O2S<5Q!#[U'!#[3Gdf1!#[3~!#[3?Q:k!&VK'<6Q!#Zp+`!#Zp,d!#Zp%!sN'7!#W:,<8Q:q!sA,9!#Zk/<7!#T<$<7!#Zk0<:Q:t!s[,;Q!#Z[-!s[%z!s[$!#W0-<<Q:x!s[,=!#ZV,d!#W/-<>Q:{!sN,?!sN,<7Q1`!sN,@Q1d!s=&2EQ:~Q;2Q;3Q;4Q;5Q;6Q;7Q;8Q;9Q!#WWg;;Q;<Q;=Q!#VC\!#Rk$!#Ta%Q;F!#T63HO3S<A!#V:0`O2S<BQ;M!#o4%;QO2S<C!st&<C!#Sa-S<D!#SdK4Q;VO4f4!#RV,4!sI&;T!s=/S<E!#SS380!s_2!#S~,S<F!~uZ!#OJD;`Q8CO7O8S<G!#NRZ!#MdI<3Q8\Q!#MHM!#IHg7O6S<HQ!#Kq>;aQ!#K%v;eQ!#J'>;hQ!#I;b;j!sd-!#H8&S<I!#H7J!#H/$!#H#$!#Gc4!#G[$!#GS$!#GKG!#Fh-4O2S<Jf!/d{'S<KQ!#F_-4Q1_!#F_-2O2f5O2S<L!#F_'!#Ew$7!#E$%4!#FR$<M!#El,8Q1zQ<M!#FR2:!#FR+4Q3{O!%oV$S<N!sa-;!sa$N!#FO85!sW&OO2f=!#FR'5!#FR>S<P!#FIK!#F=G;yQ!#F#';{fG!#Eq-LfM!#Em2?S<Q!xO$!#Ep}!s+$c!s+$d!s+$e!s+$!&g`$g!s+$!&g5$!#EF%!s+$j!s+$k!s+$l!s+$m!s+$n!s+$!#D|9LO2S<R!#D|0<R!#D|/!#D#%:O!#Dw'Q!#Dr+PO3Q!#Dm/Q!#Dh+PO3S<S!#Dh+S!#Dh5Q!#Dh$SQ:^!%Jk1!$t<&4v!tW$S<TO!$~1&!$`&$<T!$`&~!$`&EcO3S<U!v|$!$9?~!$9?v!#>PE!$9Km!$_rJ!%2U$!%CE+!$9YN9}!#3C%1!%00$!#pO1!$__6eO3S<!$y>$!$zX~!$zXA!$zR1!}Z6FO2S<W!%2g0<W!u],!}Z,7Y!}Z7R!}Z>RO3S<X!}Z,X!}Z6S!}Z%VQ:]!#OD+4j!tZ%58!#O<5!$@k~!$@k]!$a%Q!#O,$1!#O,%Y!zTW!$`p+ZQ:3!%H0$!zU:!$`n+g!$Et~!$Et}!#3[~!#3[4!$`1J!x5+!#di$57O2S<Z!#dl1!xCQ!1lf$!x@$57!#3r>!$`1,i!xC~!xC;!#3p2!#3b5SO2S<[!zW&!#3b&[!uM,!#>>,T!#3b6U!#3b=!|E$\!#3b+\!#3b5V!#3b$XQ:\!#3b+2c!tZ%9?!#[xR5o!#W~$cO2Q3F!',i+2!'4P1!#\I~!#\I[:e!#[ip7w!#[TP2bf<p+03d!#[T~!#[T9!zi%O!$4+'cO2S<]!#[['p!$3q,c!x<$!%eD'!sP$^!#[]-_!$3q'!sB$`!#[^0^!#[^%^!#[^1a!$3q'!s\$b!#[_0^!#[_%^!#[_1c!$3i'!s\$d!#[8+2b!#[`/e!$3i'!sO$f!#[a,^p!$3i-<gQ2b!s>%Q!#[b~!#[bk!#ZW,!#Y5D!#XJ~!$+A,!#XJ6!#T\~!#T\?!#T?,f4Q!#S~,!#R$lQ!#QJ~!#QJ~!#QJ6VO2S<h!#QJ1h!#QJ67X!#:26W!#:2=WO3S<i!#:2+i!#:25X!#:2$[!$c<%1yQ6J!tU%!}w$!#;b,!u4'_!#?=%!&=L$kg04^>S<k!tQ+1PQ1`O1S<l!&m'%\O3S<m!#G]g!#BTWQ!#O-X!%kuC!#G}F!&=%'<n!$%'I!#C54!%~OG!%l-$<!#C4%f1!x$/!}%/!%l$+eO!%KO~!%KOEQ9QQ<jQ<m!#X%~!#X%3!xx3!#j0%!x}+!wlAUQ7mQ<Z!#u<&!w]:Q<jf!&b/~!&b/9g04_>!}>,`Q4e!$kN~!$kNl!&k4+<n!#KdHS<o!t=&7vQ<5!#KW4S<pQ!#]F~!#]F~!#]F~!#]F[!$9V%VQ;YO3S<q!#PaUS<r!#]W1Q<4!$Rt$!#Pd8S<sQ!#]K~!#]KFQ5dg04`SS<t!&x?'4e!#=B%!'Lm&YO2S<u!'Lm+<tQ2XQ1zg04`m!s]+!'Lo,!&&|+!#5S~!#5Sp6YQ7mQ;Y!#5SCu!#5S~!#5S:S<vO4Q1=!#@5&`g04@GS<wQ1<f0O2S<x!#L{%xQ1ZQ1`Q8xO2S<yO2O2p+04Lf1g04aO!sg+Q!sb%1O2S<zO2S<{!se$zQ<yO2S<|!#AI$!s<+!s{%!$Zq$O2S<}Q8hQ<{Q<|!sJ3!%f6-YO1S<~O2S=0O2Q8jQ<{O1!%fd@<zQ<z!%fX%<zO2Q<yQ=0!&4%9Z!&33D!sJ$Q!&F-71Z!&F-8!u`$`!&F'&`O2Q8xQ<~Q90!&D{$f0O4Q<}!{B~!{B6!#WG7!$%>'!$lz-=1!$~YY!#5x@V!$Q2+1!2aJ%2S=!'Uw+!sc?=2Q6XQ<q!#C{'!#ET_!%9}$!tIP!&&R,!#PGH!yx'!#{$$Xf!'ps$f1Q1ZQ8X!#5j$=3!#JX+f1f!s2$}f2!#Ex$3J!|9%!#Ox4f0!}2&EO2p,1SfC!#gL~!#gL:i2p3Hx!#4y$pO2i2q2Hx!ur$q!|H%O8!%%r2!#nl%1_O2S=4!#o#-!#M_1!#MT&Q!#MO0=4O1g04b6Q1QQ57!&3l%!#M[%!#Os$!#OS0:YO4!#O{4Z!#O{=ZO3S=5!#O{'=5!#O{5[e!%+L/O4g03kH!sv/!%$x$!sy$O2S=6Q:MQ2mQ=6Q:P!s/'R!s/'U!s/'W!s/'ZQ2nQ=6!%j]0S=7O4S=8eQ=8Q6oQ6bQ6bQ9cQ2EO2S=9Q2UO2S=:Q=:Q6bQ!s7$p-0f0!sM+p-0f1g03lWS=;!'Fd%6eQ1=Q2U!%}d+!%#X$E!%#XVBO!%#X;f1O2!&Xk$f!&Vq%r1si2s1kn200112Y00012112r12s!s:&2!s:'Y12[!yk$2S=<Q6e!uT%Q6e!uO%!%$I$O!'zn+4S==!vk$:!sS7L!sS4>!sS=FQ1pO4Q4aO4S=?!sN=SQ1_O4Q4eO4S=@!sv@!sN,A!sN=V!ts4B!s{@{!s{+C!yT$:O1S=DO3S=EO3S=FO3S=GO3S=HO3S=IO3S=Jg040LS=K!'L`&cQ1ZQ1QQ1[Q1QQ3K!'oA,=L!#c4$=M!#eI$!s@-NQ1s!#CK'2X!u%+1S=Og041]S=P!#;R%=OO2S=Q!#C[~!#C[v6!#C[C!#Fl-!v8'!#Cm~!#Cm;=RQ<]Q<_Q<`Q<aQ<bQ<cQ<dQ<eQ<fQ!#gw2lQ:pQ:rQ:sQ:uQ:wQ:yQ:zQ:|Q!$xX3Q!xp+S!$H-+=L!#kP+=M!$H-$!sN+T!#kO,=UQ:q!sA,V!#kN/=T!#EQ$=T!#kN0=WQ:t!s[,X!#kM/!s[%z!s[$!#kM-=YQ:x!s[,Z!#j{+=M!#kL-=[Q:{!sN,\!sN-TQ=!#eo'S=]Q=M!s=&!#kJ~!#kJ%!#k>BQ!#FC4!s%0!$H'$?!$Gc/6~O2S=^!s:'B!$u0,!$tv$8O2S=_!$H$&!$Hh'!$ux970O2S=`!$ux'!t$,!t<%_O2S=a!sb3<BO3Q!$uy+!$I9%O2!u%4!sW'=^!$w&+C!$JK,!sF+_O3S=b!u+<=`!$K$2!$Jr'<B!tX9!$Ja&S=c!$wG?!$J[&:!s625!$ur%9O2O4O4f2!s\;!sL$7O2O4f:!$JS-!$wS?:Q;U!sW$!su9:!tC&3!$LV9!sL%8!tC5O4S=d!$KrZ!$v\I!$vB%4O2S=e!$qV2!$vb'11Q3!0;Z$3Q;\!$vY,S=f!#s2Z!$McDm!u1G3VO2S=g!$w4/!th%h!#tt~2E!%mE%!vN%=eQ7zO3Q6YO3!$u<6!vd'!#=1&iO3Q=g!vg0j!vg|!#l_E!to+5?!to%k!#NAHk!w>6l!w>~!w>$!w8'8I!w38=2O3S=mQ=kO3S=nO!#y[3!v~~!v~A5@O2S=!%tQ';o!te_!vLJ!~40cQ=o!%%OM!t#@;\!$|SO!#W@W<Q!%w=+!~L%GO2S=p!$x{$=!#Vt&S=r!$WW:>O6!#W:a:f!$>g+=2!%CB$=s!|,H!s[&s!~u%!$?U+f!#hd&!uP$=iQ7o!#3B%!&ue/!$W$%=t!$x?P!s+$!$%P-^!s+$_i2t4__x7!s4$ti2u4__x8!s4$ui2v4__x9!s4$vi2w5__x1!#_P$w!s+$!$&=0!#A+I!$wx'5!#Ee&Yf:O2f6!#EX-u!#EJ$f<Q1}f:!#E@1v!$X6,Q!$ub$3J!#LU-!#Ff'f5O2f;!t#/w!$Y:/!%Xs$f;!t/2x!$Y?/9!$xx16O2f<O2S=yO!$yx6<!$wM$!s@&!$+o';!sg,7!$XC$O!$y^0<!$y^$1!$Xt,;!$xE&D!$$A+!t^$kO2S=!s3$:!s3&{!#Z?'={!v#1!sN$!st$f9!vC/!#]G1!$Yd2=|!sA;!s++!$-t<!$yA-t!s+$u!s+$!3-`$!3-[$!'Kl6}f!$=Z%!vi%EO2S=}f?fEfLfSf>p!$Z@'FfMfTfDfJfKfQfRfXfYp!1^2%3_OFS=~!{j$!#O5pOi2x2r!$#P$xi2y2q!s2%yi2z3H!+@C%zi2{3H!+@b%{i2|3H!+A%%|i2}3H!+AH%}i2~3H!+Ag%~i302r1pB2130i312q!s2%1i323H!+BF$32i333H!+Be$33i343H!+C+$34i353H!+CK$35i362H9!s2$!tF%!$1rr:Q!#]#C@!#]#V=O!%]Y<>0!'Hi8O2S>1eQ!s&'6oQ=:Q=<Q=>Q=IQ!#X{-=NQ1l!#XH'=OQ=PQ=QQ!#T1O<6Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q!$r81=SQ=UQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q!#QZ~!#QZ{!#No&!#P9+N!s/'!#QX-M!#Nd/Q!#NX/!#K}D!#JVD!#I6D!#GYD!#Eb~!#Eb1U!#Eb$!#EF6!#=Wj!#=O$!#=G$!#=?$!#=6b=uQ=vQ=wQ!#;M4_O2Q!#;<,!#8q~!#8q4Q!#7zx!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$!tL$3!#6c$!#6v$!#71%!s+$4!s+$5p!#6u~!#6u=>0!'O&8O2S>2eQ!s&'!#5v+?Q=H!#5v'p,!'{w&Q4aQ8_g043@S>3!#|4&_!$`v~!$`v4!#g+gV!{5$>O2S>4!#g7M2>!#g2~!#g2<!$#E~!$#E7!$5s=!${T9K!#5MF8JQ>4!#LG%!'$HQ8M!#F@%8L!wM$!'Y>~!'Y>P!}/BFO2S>5!'B%-O2S>6eQ!s&'!},,@Q=Gg03mbg03oD!s|&!1cB&!#@='3~Q3{!'Am$Q8xf0!}>'xO2S>7Q<v!yD~!yDj!#^dE7o!#Ta$>8Q7mQ!$k-'!y|G<YQ;!#SE/>8!sr$!z/Q1zQ1Qf0!%#q$>9!#M=%0Q1VO!'5'$S>:!#Mm'>:!%i&%ZQ>9!#NV%!z[/2sp!z\~!z\>i374FRfvpB2137!zjC!'7V1O2S>;eQ!s&'!zg,AQ=F!#8n4`!zP%Q>3Q!zF~!zFo!'f}B!$CC$!#4Y'S><!#4\JYQ1zQ=3Q8EO2S>=!#4W~!#4Wc>5!xc3>eQ!s&'!xc,BQ=E!#MK22c!#MKa!#Ly~!#Ly~!#Ly$!%@N:H!#tL,!#M0$b!#Lm3!#tQ'!#tL7!#rK&!#s~83Q!%ki2!#sw,;Sf6Q!%kG$!#riZ!#pxDa!#gjAo!#lU3!#Mn~!#pj2p!#pj6=m!#iBP!#lL~;\!#lA'e!#lA~!#lA&p!#lA/!#w7/!#kM~Q!$kA%!#<k+Q;h!#j|g!&/2'!#>OF:f!#jnA2!#jn?!#T2e!#SrK!#iO$7Q1}f6!#hF/!#iL25!#iL2!%b9,!#h?-7O2f:!#h?47!#h?+4O2f8!#h?-!#h2&;wO2S>?f<!#h--5!#gy$>@Q>@!#A5+@!#g|0>@!#Ae%6!+3g$!#g|H!#UnQ!#gI8!$1|$Q=}fE!3R}&!#g9&!#g5%p+03XO!#<e$!#V,u!#U[~!#U[bV!#U[9AeQ!s&'!#>-+CQ=D!%At0!t+7!+^:'!$RV%P!#DF2!s,$!#DG~!#DGv!'SDB!#3D$7o!#K/+!#R,Q9A!|^&0!#JW$!#R+~!#R+O!%>v0!#Da>{!#Da/BeQ!s&'9L!yY%!'9b2g044bS>C!sy&>0!$FD%==Q=JO3S>DO3S>EeQ>EQ5iQ6M!$F9$>FQ>DO2Q1IQ>Fg045nS>GQ22g047;S>HQ7CQ6\Q2mQ2kQ2p!s/7nQ2k!$MY&S>IQ2mQ1?Q9cO1Q6kQ9c!+5a,>J!sD/!s41!sR&Q!$:I$!s<2F!s<1!s`8]!#C~$!s<&!$O;1>Kg048US>LQ2MQ9eQ:FQ3\!z~$!#p7N>O!#p7-O2Q=7O5O7Q!v|%MdQ>Mg049gp,2fxQ22Q!v`%>IQ>K!tD&=7p+05B!tFQ?!tF0S>NQ6u!#qX$Q2M!+pD%@Q2Og04;8Q7GQ2PO1S>OQ2mQ9cQ6}!$JT%m!wV&2g!s4,S!sK,4`!s=+6}Q4a!s40b!s40c!s40d!s4,|Q7VQ9_!ww%9cQ7H!s/']!sW,70!se/71!s402!s403!s404!s405!s406!s407!s4+9_!s=-9!uo,F!s=-;!sb0<!s40=!s40>!s40?!s40@!s40A!s40B!s40C!s40DO1Q2n!zv%3!s$aS>PQ2mg04<GS>Qg04bV!&S<%4eQ7Q!':~$>QO1O3S>RQ33Q7\!tZ%:?Q!&Zv'!&Ze'!&ZT'!&ZC':DQ!&ZL134!';L%9hO1O1S>!'=8%!sJ0!#R#%!sB88!s=84`!s=9a!s=9b!s=9c!s=9d!s=9e!s=86_!s=9~!s=870!s=9!us972!s=93!s=94!s=95!s=96!s=97!s=9!wM979!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=%!&b\-!s$c!t2$KQ:L!s/'O!s/&7Y!s8'T!s8'X!s8'YQ2nQ:K!}m%T!ss1!$d1$:KO2S>UQ!&^m$!sc%7YO!~N%UO1O3Q>!'P'$bQ=:Q9cO2S>VQ6e!s4%Q=CQ7]!ux%!s=0B!+rw+!sB4@Q7F!s=6?!#3o%!s=2>!sp>=!sB/nQ>V!#5`19S>WQ9O!#@l%5iQ6bg04=SS>XQ6M!'Qz$2S>YQ6eQ!s9,Q!s[$O4S>Z!#@r%Yg04>b!#=0+6\!#=3%!#>W4>N!#=v%S>[Q2!'S-%8Q>ZO3dQ6]g04?iS>\Q16f0O1Q16f1!0c\$1IQ16f2O1f1f0!'V['<wf3f2O2!s/%!+Py$>!0cz%!sI,2f1!sI%!$fD$!4Lm$6f3O1!sA$!$;S&>^Q>]!sB&4O1!t$$!sB&g04A!24o&3f0n20!$jv&12!s-%0i382b2pB0138i392b1!s2$!$>m$[S>_Q!uM4>^pB1138!s+$9pB1!sO$`f0Q1<Q2NQ1PQ2MO1S>a!'`;&M!w8%!uM$!sK%!uO$Q1<Q>aO2O3dO!$6A$o!4AV&f2Q8[Q>FQ>D!s+$!#FJ&!$4G$C!$4GV@O!$4G=bf0O3i3:1l!uu$:f1Q>G!y17[O7f0O6ON!,4<+1yg04AUS>cQ>bg04B`Q>WO1S>d!xa%yQ2!$pj&!4?j$4Cjg04E8Q9eg04FFO2Q>d!$X]$pO3S>eQ!'WU&!xr%S>f!'Wa%!-+75!tM%GOS>g!$ou%AQ>bQ>WO4!,5r:!-/B%5!-/B&!s@%f0!'TT%!u;$HY!u;&hO2O1g04IaS>iQ>b!s_$g04Jn!sG&jO!,6b$O4!#Vt&!,40$!v?/Q>c!x%&D!x%WA!x%?kQ!w/0!v\+!vS+F!vS8Q!vN+BQ>k!vN@!2$P%5B!vN:kQ!vD%Q>iQ>k!sy&!v59!,:bOF!tF&D!so$S>l!,:eZE!,:e'C!vp&CO!,:eCG!,:esH!{3%m!wR1!#]D&!#]L+!,:h3!yZ2F!yZWC!yZ?n!yZ=!t}3!yQ0DQ>n!yQ5>l!y:5n!y:/n!sb&!y:3!u\0G!u\WD!u\?oQ>df1!u\5!wg+I!|8BEQ>o!|8@!-5E%5E!|811!u|'o!u|/o!sy&!u|1!|0PJ!t>&H!|0&p!|0[I!|0+G!vh&G!|0EK!|0tL!|0%q!|0T!yL+I!yLWF!yL=Q>df3!yI51Jf6f1O2Q!tz3!yF0H!tc&J!tcWG!{1?r!}+6p!z-+4!z-'r!z-/!tY$H!z-4!uP57!%2X$!wX$M!{yBI!uY&K!uYWH!uY?s!|x@!-9>%5I!|x15!up's!up/s!sP%!up0!|vPN!t<&L!|v&t!|v[M!|v+K!uz&K!|vEO!|vtPf!,MgV!y=29!y=-O!y=BL!y=&N!y=WK!y=?u!{p6t!x~+8!x~'u!x~/u!ta%!x~1!t}/M!t}&O!t}WL!t}?v!{<@!-<1%5M!{<19!u<'v!u</v!sP%!u<-!{:PR!t:&P!{:&w!{:[Q!{:+O!ux&O!{:ES!{:tT!{:X!xa+O!xa&Q!xaWN!#97>!z]4w!xG+<Q!'{L-R!tIWO!z+?x!yF/!xd$P!yF1!y19!->c%5!->c$S>y!u#+=Q1P!#jo%zg04cbS>{!sP%<lQ!,VC$!te%!->N$!t7'S>|!%Kn+!v%/!t$2!v%+S!v%WP!v%?}Q>O!v%+}!u&%>R!v%D!2?l%5R!}H1>Q>zQ!uq%R!uq3Q!uq0!zN%ef0O1Q>|Q>_Q!#V%'QQ>!%O\&2P!#Uy2Q!#Uy+z!#Uy/!#7#&K!sM$P!4~7&<!sj$dO3Q>zO3Q8[Q1=Q>z!|1$!uQ9V!uQ&T!uQ1@f0!uP&T!uP3S!uP0i3;1bpB013;f1Q2Qf0O6!t:;U!t:&S!t:1?!u{$!t;$S!t;3R!ve1!w0$!#4HQU!u<$!u0%<g04djp!-?>\!vQ$!s|,!tt&TO1Q1`f0!$#Q~!$#QQ!$#7@VQ8\!%o++!$#&E!zS$8XQ8XO3pB!#~v~!#~vEC!xqSV!yu&U!yu3T!yu'S!x=2O2O<!zO%!2DdD5VO8g04fQ!ynT!2du+!3,d+p+05WQ1`!tv0V!#fL$~!yy~!yy7<oQ<p!&If-4=O!&=-~!&=-:8[Q2UQ4eQ2U!$7j%1`!+{L'S?0!%h6%012[S?1!%kr~!%kr>Q<rQ<s!&H,-4?O!&;8~!&;8EQ1zQ<y!&PL$?2eQ3\Q1@Q>~O2S?3g04h1S?4!y~3?5O6!w:/g04iGS?6!3EUF!{'%O8S?7!wk-!&|L$[g04jVQ6!-39&3AQ1Q!sa%O2!#oj$6c!sE+p,!26N&!s>1!2%[1!sC37!sC?!1iy/!sC2!1_20!sC3!+5K&47!s}6!1Rp+^O4Q2nQ6!$$G1S?8O3!%hk$g04k!&8/$41Q?8!s;%!#9/~!#9/Q8W!#8]D8Y!#8R~!#8RF!+dl%!-G_$?9eQ?9!+`~~!+`~R><!vcE>=!vc~!vcK!~{$DO2S?:eQ?:eO7O5Q?6Q!}t%8xO3eQ?3Q!~p$!v}~!v}3!&E0<!%lRx!$RF$!%jw+!'WaL!,HK1=2O3S?;!$Qf+!$NJJ!&zu-yQ7w!%js$zf1!%qc$!#Qp%1!$K96Rf0Q5cQ3_Q3^p+01E!#JC%!#Bs~!#Bs4E!5>TB!#Bb%WQ<lQ>~O3O8g04LZS?<!#WUL!3Fx%5!3FxW!#C6'!3Fx'5!3Fx%5Y!#WRD!3Fxs5!3FxSfDQ?<!vBD!07;%5Y!#M|0EQ2!5D>&!vSX!07L'5!07L%5!07LD5!07LJ!#b,'EQ2[O2S?=Q2]!+X10fE!+We$?>!5B;,!sG3aO2S??Q2d!sA5fO2S?@Q2hO3!wU01JfG!#cJ,!08TK!{5&X!#Jq2W!#Jq$S?AQ9Q!wj;Z!wj&X!wj1DQ2QQ?A!wk]Y!sd$!wl$W!t^/S?BO<S?C!sy$!#L?@Q?AO8S?D!x?9[!x?'S?EQ2WQ!5Ha&!v+&^!v+3]!tL%FO3!5I%6!y%;S?G!x,0D!y+&H!y+$S?I!sD3!y/$J!5HD-?K!sJ3!y2$L!y2$S?M!sD3!y5$N!y5$S?O!}g1s!y2&\!y25S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?VO2f4Q9QQ?CQ?Vg04m?!x?U?BQ?B!-^x$1CQ?BO2O?!sz$DQ?Uf0!s1$GQ?T!wv,!wc'g04n\!x%&^!wH%Q1`Q?Ff!%/+'lf5O1!$_e$Q2Xf5!ww%W!#=~~!#=~/!$b80!$nb0!$nP+_Q;LO!$nL4S?X!$nO?!%b2&;Tf3!%c6=80!sE/!sQ1!#?UB!$lVF>Q8?!$Yp$!+MW+!$i?X8BQ8!''L\:eQ!,sD/7p!$gXW!$gF&!x'21zQ:3!,4>$yQ8Ff!#p^%<Jf6O!%L5&!+NY-!~_1!$ds4!$da%f0Q3LQ3u!|:%2spfIfEp+03ip+04EO!%K2$!#@{~!#@{,i3<5cst!'Fq$3<!s;$O!|Y1!|Jb!&CmZ!$kh2!|$B2Q!'7~/!%k5,!|?%V!'8R/?Y!{qd?;Q!'xo-!{f[C!$p~AaQ!'Vx-!%_^x!#JL%p!uA'<H!#JLJ!u{%!&GF,O!&_ub!xg5!$f$%f1O2S?Z!#Jf$yf5Q1zf3!'3H%Q1!$q#&5!'TY$!s[&3!}j$9=!}[N]!}a5!$qF$3~!&7K$!#:o$2XfJO1fKfFp+03kp+04GO!-o/$!#^Z~!#^Z=!}s+!$s0&2Xf!'o;$?[!uy$e!~5p!#eK^E!#a|~!#a|8!v<+!#a='!#e-+!#5=~!#5=@!#e85G!#e8~!#e8D!vF+!#e3+?FO2S?\Q!#e--!#G,%]!#e-0!,:c'f6!#BY'!&G]$1zQ?0f6!#K4'[!zJ~!zJ>!$~76!%2d=!#C$-!sM2C!sM-O!#CO5O!%2w280!#::33Q!#9}k!#7b+!#8mA!#CdE=p!#CdT!'Hj9!$wlE=qQ8@!t<%=i!%,+M=i!%3+$7mQ=q!#;db=r!#Dv1!#<Jsi!#<J7!vUW!x_%!u{+8UO3S?^!vXN?^!${~'!xN+!%0=c!#=U??Z!+99'Qf4Q1V!+oR$!,Fr+<OQ3{!'l$$Q!'Js$<O!#=n&>?!#=g$yQ;sf9!s\-f5!#HV$Zf!&J_$S?_!#>7&Q?_Q1Y!'LC$O!%-p^!#I%3!-;`%Q2XfHO1fIfDfEp+01L!#I7,!vN%!#:{~!#:{;!v9$?[!#6s'<y!uy%eQ?\Q?]O6O=i3=3Ha!$`k$=i3>3Ha!$`l$>i3?2Hc!s2$?i3@2v0!s2$@i3A2w!s2%Ai3B2a!s2%BQ9QQ?IQ?Sg04M4S?`Q1=Q?H!$4a/Z!$4aVWO!$4a<?ag04MRS?bQ>PQ2[O2O2O1Q2]f@Q2[!,CQ$1=Q2]O2S?cO6Q?I!$2U%2]Q1=!#XQ$f0Q2]!#wk$3;Q?cQ?=f0O6i3C1!we$3C!uR$KQ?RQ!uM&J!uM&?aQ!tI&_!tI&!#ZC&f@Q2_!tO+!#ZY'2S?dO6Q?K!tU&!-g1'!t[-!#[-+!ta'dQ?>f0O6!t\-MQ?Q!t\'L!t\4a!v#'df@Q2a!v#,dO2S?eO6Q?M!v#'d!v#0d!tD,eQ??!tD2OQ?P!tD'N!tD4f!uz+Q2gO1S?ff@Q2f!tL+?fO2!-j-$!sf%?f!$7+'?f!tT0h!tT+!$8[,?fQ2h!$8[&gO!$8[0?f!$8['2h!$8[0?@!u<-2jQ2qf>f1g04N\f1Q2oQ2oQ6]f0O5O2i3D2Hr!tJ$DpB0123!&Uh-!s$'i3E4HAF!%8f$Ei3F4HAF!#S;$Fi3G4HDI!sB%Gi3H4HDI!sB%Hi3I3Hms!s3$!~$%oi3J4__rc!s:$J!tG$Ii3K4Hinv!s4$K!&bk$n211100001012!s/$0!$>l$oi3L3Hf!u&%L!sSEM2HR!sR$M!sRC!s+$5!sL'0!sL-126000i3N1e!u-$Ni3O5Hacc!uQ%Oi3P4Hac!uK%Pi3Q4Hsok!s4$Qi3R3Hfb!s3$Ri3S3Hv!s3%Si3T5Hpin!sk%Ti3U4Hsc!vg%Ui3V4Hsc!vg%Vi3W2C!s2%Wi3X3C5!xN%X!s9'Y4C17!%=H$Yi3Z3AM7!uk$Zi3[3AM6!s3$[!uR+0!vL;\3AM5!sS$\!sSE]3AM4!sS$]!sSE^3AM!{K%^!w%7!sS1_3AM!#7K$_!sSE`3AM!#7k$`!sSEa3AM!#7h$a!x~?!zi%b3A0!wV%bi3c3Wao!s3$ci3d4Wlb!x#%di3e3Ww!s3%ei3f3US8!s3$fi3g3L4!t=%gi3h3L88!s3$h!zvEi3L9!w}%i!sSEj4L10!wQ%j!sTEk4L20!tW%k!sTEl4L2!s4%3l!sTEm3L6!tW%m!sSEn3L4!tV%n!sSEo4L12!tV%o!sTEp4L11!yY%p!sTEq4L13!w4%q!sTEr4L16!tX%r!sTEs2L!uZ%s!z\Et3L1!tU%t!sSEu4L14!w2%u!tUEv4L16!tW%v!sTEw3L2!t%%w!sSEx3L7!w1%x!sSEy3L5!uY%y!sSEz4L12!u'%z!sTE{4L18!u+%{!sTE|4L15!u,%|!w3E}3L8!xa%}!sS?!#3>$~2G!t#%~i402G1pB0140!s^+0!s^82i413_H!s_$41i423SST!s3$2!tmD433SPB!sS$3!sSE43_H!tb%4!sSE53_H!s3$45!sSE62_H!sR$6!sRE73SSS!sS$7!sSE83RTC!sS$8!wEC!$^0N2!$&=%2!1:R_2!$&+'2!$&+%2!$&+D2!1:Rs2!1:RUe!z+'92A!}L$49!ze?!wS%:2A5!sR$:!sRC!y{2!sL?!ytD!ynK;2A!{C%;!sRE<2A!{B%!-HA%!#368!ylT>!yl&<!ylW!4;#'=!yl+;!yl&;!yl,!4;#:?!ylt@!ylVi4=3HHIpB214=i4>3Hfl!s3$>i4?3HKF!s3$?i4@3HIN!wH$@i4A4HOU!#5I$A!zDEB5Hstrm!sU$B!xYEC3H!#5x%C!sSED3HHD!sS$D!sSEE3HPV!sS$E!sSEF2HW!sR$F!sREG2H!#5w$G!sREH3Hsp!sS$H!sS?2!sS$I2H!#6K$Ii4J4HGR!vd%Ji4K2MF!s2$K!tAEL3_H!#3:$L!sSEM3_H!#3;$M!sSEN3_H4!sS$N!sSC!y>EO3_H3!ss$O!sSC!sL$1!syEP2Zs!sR$P!sxH!#<TC!sL$!#5We2!sL'Oi4Q2MP!s2$Q!w6ER2M!z#%R!tRH1!sLH!ul~!ul1!u:%S3Hsc!sS$S!sS'!#7r:i4T4El!-n?$4Ti4U3Eh!s3%U!xjEV3Ew!sS%V!sS=i4W3HS!z4%Wi4X3HRZ!s3$X!t/EY2H!#4V$Y!u>+0!u>;Z4Hstr!sT$Zi4[3P19!s3$[i4\2P!s2%\i4]3P2!#;Z$]i4^2P8!s2$^i4_2P!#EF$_i4`4HSPL!s4$`i4a3HA!~h%ai4b3HDI!s3$bi4c1X!s1$!w3$2Zi4d2m!t'%di4e4reg!v=%eo").
Qed.

End Walk.
End FXG.
