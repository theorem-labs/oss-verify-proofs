(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 6a3134d313706e56200e4d5fd79978f1 *)
               
(* pc-inflate            (ASan deflate side, footprint form;          , the fast lz arm): deflate_fast on the dsl ASan
   image, the two ways into the tally: back from longest_match (f + 0x800: match_length := the result, the loop
   registers reloaded) and the dispatch (f + 0x324: match_length read back); each goes to the match arm (f + 0x340,
   match_length >= MIN_MATCH) or the literal arm (f + 0x834). DSlA6a_7.lmret_blkL's shape. Kit: DFsA6a_1's
   (                    ). *)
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
Ltac2 kr_t_DFsA6a_6 () := KReplay.lz_vm "#%K8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'6a!vB25Logic3and00C9!tAT2E17BitsLib2BR!u&g6Segs6a8s6a_segs!{B>Z!zuI1!xerFdC56Stdlib6ZArith6BinInt1Z3mulC!{ir>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9t;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8]hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Buh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LeB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#V|;:comparison!t2>7!sL%eK!#Wk@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[=<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c8-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#yZ?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|9&63FXG4Walk=!z#%!#jf$S!xD`=!#\o$!zy'!#o-UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#5>g!~5&A6a4AF!$$Pq4SPLL!sxp5FRETL!w3V8PropExec4getrK!$0mC1!#V17!#Vq$1!#6x@4BvWf!#y59x00I!z3U4LibA5ExecF7mstepsF00!u{`mks!#fOg!$+#%7s6a_rom!}ky4mpcL!#?gr@set_match_!#z$%!~k_4cell!{Pp6IREGSL!tdY9!#z|$Tac6reg!#a94!#Ti22!#?{Y!$2d%6BR!#c3]!#dn&;d!#tKk:dsl_arrays!yNf9TreeM!s0$tree_len!toc9dsl_pendA!sob8d!#Iq&!#Cjo5dsh_K!szq9dsh_flush!#:Wq6dka_hiC;!s|a7!#N\%:HIGHMEM_LO!twr!#ne%s_amem!t}k8amem_rng!#4,gRtCellsA9rt_c!s0$!tvdShadowA4shz0!ssk3shz!src6StackA8stk_!tj$!v^b5AUB218Ck6aStmt<ck_tabs!t&h!#C12rwin!x^h!vn%E1<shbase!xb%!#V#75proj1!x/k9!t>&ok!x5j6uar_on!#KIVLib4Step8rw!uv&!|Xo8A_UARGOTI!tiY5!sm$4cell00K!sje!#F<A7Z_to_bv!w]j5!ut$!vop;rt_!sO$mem!t#p:rt_l!#6S$!{Mk7A_SHGOT!svpVAR!#6FkSHB!$%f<div!w#g7TrApi6a6ubt_S8!#@8qUBT_!#cE=modulo!#W@^Slow6_1_free6wf_wsz!suolbs!suk5wf_ao!#t,59SatDivModCZ_mod!$%M%!$&d&!sWBdiv!sW2!w4;8leb_spec!#rq;8BoolSpec!$&3=3lebK!#sv96Forall02I!#NmX!#M/$8sideco!$XN\!sn+c_denot!#Neb3mkE!$LY;3app!#OncNoVa!$I+Z!sm,2F0!uadF0'K!x'i5!snY!$Nz,4expr0:!snj3!snj2!snj1!w-j1K!#bt?5Instr;branch_!sX$2!tHj3!sn`6!#N-$!u6V6!#:Cg!#<S$Sym6sh0_rd!#`A^3rdnC!y,c2ed!$FVC1!#hQ:?!s<26BvBase=!#jp%e_to_Z!~|c=symex_read_!$\F=9mod_small!$0;A9and_morph!sOB6eq_iff!#|08!$1g$f!t;C6mkapp2!sLB3in!$3+68ZifyInst7Inj_Z_Z!$2eDapp!#;nB1!#:~_9scs!#;#h=!t^%_o!$5P$!stb7pins_okI!#5~h0!|gev!uJd8vb_go!#=:e8f!soj7rg!so$I!#7&f!$G&=div_mo!#I:<=mod_pos_boun!sMBneg!sM25!|l%PreOmega1Z;div_0_r_ext!sL>mod!sL'!$27J!$Ci>3Pol!#s\-!$R353!#}[E7!~-`7flat_ok!#EA<snd!t0`6sok!t/@fst!#9WJ>Riscv!sE+8store_ok!{>c>!#9Z$!su'!#wQ2!$Be%e!$A{Ee!#7JA7!$Ct%!~1d!}@&!~1W!#y3,6acc_in!ska<rng_acc_litZ!#x?yFRsd!$?4M3!tUy3FRf!t$|!$7nZ!y&%F7accs!{r\!sl'8run_accs!#zYo5dfsCA!{Zc;entry!%1z$!u\a<!~N$F!$Q[$!#Jo_9sym!%3\%1!#;\`s!uT$!#fOW!sl5!tZa!uK-!#X\`3run!%6j=N00!#hI@5bv_eq!#;#`reg!{}]!vu+_reg!#Audchanged!sndsr_pi!$#YZ!uJ&5sr_i!#=qainv!vyc4s_pc!sh`9mem!#KY^!v-+_log!#RIRZ_to_le_!$=I$!#i>oBDI_s!$3X1!#y'p9AF!$?S]!%/[%D!ti%_!v$1!wPY!$5Q$;!$GR,!so`A!$HC-later!$k}9x!$nvr7DI_eqst!u5`@cell!$[{-!$T;;tra!~lb6s!%,p]!#4H+:!$8k$_sub".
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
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
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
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
Lemma FRf : rng RNG (sp - 5040) 5040.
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

(*             (C5 relabel): r2's image-shadow bounds are shadow_of terms over AddrA numerals (11-15 had literals);
   lia cannot read the Z.shiftr inside shadow_of, so each closed term is computed first *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
(*            's                 (    , proof only; applied here by            ): keep only the Z-arithmetic facts
   before a whole-context Z.div_mod_to_equations (           's Ltac profile: 72 percent of InitBlk6a's run-320 sentence
   was that tactic generalizing every division in the context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
  shadow_num;
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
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
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

(*             speed (C5             ,    ): the computed frame-offset branch before the two lia same-cell branches (each frame store paid two failing full-context lia before it) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a in H.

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
  ltac2:(KReplay.run1z (kr_t_DFsA6a_6 ()) [] "#'`6p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007gS1Af4f3f2O<g009?S1Bg009ZS1Cg00:[S1Dg00;oS1E!uR5<MS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=2S1M!vP:Q1@O6S1N!vu1g00>CS1Og00>`S1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@?S1S!wiFQ1@Q1Af5f4g00APS1Tf3!xR$BjS1U!s2&DBS1V!s2&EZS1Wf3O1O?!t8%G2S1XQ!y;$GLS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HfS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JCS1[g00J_S1\!u,&AO2S1]f3O2Q!sB$K<S1^!u<$KYS1_g00L9S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00LYS1af8g00M[S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00N_!uEC5flushp,2ra!uR-p,2HHO<g00P6!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QOS1cQ1Df@g00RRS1dp,1pO!#5}$!#4k$SZS1eg00T9S1f!s8$TXS1g!vA$Tf?O1!ua$UjS1h!s:/O7!w&$!t'+W<S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XBS1l!t#'jQ!se,V!se1V!se-g00YHS1m!sj'ZSS1n!sj%!vm&1SQ1W!sX$6!sV%[YS1o!sV$!sH$!sD'4!sD%\bS1p!sA23!sA%^>S1q!x#MAf@!sg'<g00_SS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`eS1sf[O1Q1B!sn%!s3&g00b<S1tg00cCS1u!tyBWfZO1O8f\f[O!#Lw%dUS1vf[Q!#\}'@O2S1wQ1@O3Q19g00eYS1xQ1XQ1;!u4%f0O1g00f2S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fTS1}g00gbS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i;S21!s`+O2O1S22g00jVS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l3S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lQ!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00mlS2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nIS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00neS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1102S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/18S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012=S2{!$AW3!$G;<!#9F4!#9C14O1S2|!#996S2}O6!uM1Q1R!tz&g!tz&e!tz%dO3S2~p+01f!$BuN2}!$J+62Q2RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r5$!#Bc$Y!sH+!$>[8!sE+!$>^5!sB+!$>a0S35O2g012X!#?vS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0142S36!#AB2f!vH$2S37O1S38!#;+&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014WS3@Q1jQ2NO2S3AQ!#?B%jO2S3!#E>'NO2!s?&2OO2!#^M$S3C!s/'D!tF'!s\$Eg015?S3Fg015[S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016?S3Jg016Yg017?!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017`S3Mg018@S3NO1Q1>Q3NO1g018lS3O!sK%9JS3PQ1=f!xZ$Q!t8$9hS3RQ1=O1O4S3Sg01:FS3T!s8$g01:dS3Ug01;HS3V!s;'<3S3Wg01<RS3XQ3Xg01=2S3Yg01=RS3ZQ!sQ&Q3WQ!sG$Q!sB$>6S3[!tX%>aS3\!s1%?DS3]!u>$3O2S3^g01?gS3_Q1=Q3!tw$`O3S3ag01@JS3bQ!sT&!#E$%2S3cO4g01A1S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AQ!ss,YO2S3hg01B3f0f2Q!wo$BeS3ig01CES3jO2Q1XQ!s6%ef0f!w~$jO3dg01DQ!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E5&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7n$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E0S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Ns$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<J%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$89$Q2~!$H6D!#8A&!$H9+!s8+!$?_,!sq$!$@B8!sg4!s8,O7S3u!sj1!$9q8!sj4V!sj0v!sj$m!sj'!$4h5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q3,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01ESS42!#>D]Q1fQ1kg01FjS43g01GUS44!s<%O2Q3Bg01GmS45g01HRS46Q1=Q44Q1_Q2Ug01I1S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01ISS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$Ve&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[D$2|O1S4DO2S4EQ45Q!w;1Q47!vz&49Q4CQ4D!w'&!sX%F!w'~!w'+4<Q!vs+!tE%G!vsC4E!vsQO@g01J:S4Hg01KAS4Ig01K!#7g$=O2S4JQ1fg01L=Q2}!{[%2sp!{`1O6S4Kg01MPS4L!s`%Q29Q29O4S4MO4S4NQ4IQ4JQ1kQ4KQ4MO4!|d$N0S4OQ1Dp!#J-$!#6%Fg!#6%3!s8$p!#H//UQ!#G}4g!#G}%4PO1S4Q!#GR+!s7%RO2S4S!#H$/fO2S4TO1S4U!sT-T!sl%V!|e~!uw'O2S4WQ3bQ4W!xeC1[!vT,!sc'!xwCS4X!xz/S4YQ4QQ4SQ4UQ!uV=p-0Q!#?I6PQ1=f!u%$Z!#?<Ag01O?S4[!#?XSQ4:!{v$^!v+&g01OcS4\!sX7f3O6S4]!#G#J4:Q3b!t$,S4^!#@+Bi2>4__p!#EO$>!v4&1B!#M?$f0!#EA+29!v5%_!#?s3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#iZ&7O1S4`O2S4aQ!#O:'4`!#O:+JQ1j!s7$S4b!#OE'4c!s/'d!#N`%!#O0$4`!#O0+!#O&%4e!#O&/!sk,!#O&%4fQ3LQ4cf4Q3KO1S4g!y],1!#Nn%PGS4hQ3Ng01PgS4ig01QSS4j!sD%R<S4k!sR$kO2S4lQ!s?$Q!s:&!$h?%2S4m!s9'!}q$nO3S4oO3S4pg01ReS4qO2!zw'O3S4r!#GG2!s+%mf2!}k'O4f!}w+O4S4s!#GWB!{<:!zb:5O6S4t!~pB!#H/%g01SQS4u!uo$<!#H2&4O2S4vO3S4wO3Q3bg01T4S4x!sL&11Q2M!uc%y!{A&O7S4z!{{,!#InTQ3cg01TWS4{Q4w!#4G&!#PuH!#JK&!u=&WQ3cO3O3S4|Q3bQ!u,,8O3S4}!}C+~O8!#JKH!#JC$!}I1!s%%Bf3!#JQ&!#n`$f!#yg$!#mj%5!#ws%f!$6:%f3O2S51O!s['!s=%!#6X$f!$sF$!{N0!#K+7!~C,V!#]++!#:l-21!#:l$!~_'PfqO6!~a%i2?!#P\$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PP&!|%/!|5:!|2Z!yPAe!#Pg,5O2S52!z8'!|j:4O6S53!zX/!{QW\Q1=Q52Q3`!|m$!#8p+!s}+4^!z[P>S54!zX-!#76$}f1!#W0$!#WA%2!#[0$55!#9:,2!z+B>S56f0Q2P!#W['mfUp+01bO!#WG$!#9LGS57!yFB4aQ4dQ4eQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$2|O2S58Q3bQ!#5i,!y;aoQ3bQ58!#5aP!s[$!#5:'!#57VS59!#5:6f!#5'&Q3s!#4l&!#4}$:!#4bKS5;!$'K%}!ye$O2S5<!#Y%4oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5=!z;B1=!s%34hQ3NQ4i!#>Q/4?O2S5>!s:1>O2S5?!s:'lQ4mO3S5@O3S5AO3S5BQ4qO2!sw3!sl3=O2S5CQ4nO3S5DO3Q!#?;15EO3!#6@8PQ1=f4O2S5Ff2!s5&5O2S5G!#6=$!sL%!{m%f3!s\06O2S5Hf6!|4/S5IO4S5J!#H;DU>S5K!{=V!#=C$!#g@$!|J%SO2S5LQ3eO3S5M!s-$!#G]05N!#>?P!#@V'GO2S5OO3S5PO3S5Q!|`$M!#@A+5R!#@AaQ4{Q5P!}Y4U!v6\pQ4vO3S5S!ty$L!ux+T!#9gfL!#9g+!#dj'5U!t$+!x=W!#BA$!su+!sSA!uL%!xF-V!#4Q$S5W!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i4,!s%'g01UbS5X!#4s$Q1\f5!#j5$5Y!#l%$0!#fr'!#CZ&4O2O2Q5Y!#CZ$Z!#CZ1!||$[!#CZ'4!s7%\f7O2S5]!#<j%8!#<j%^!sD%_Q!tO'f4!#D2-5O2O2f6!tP+6!sl%`!~@%a!#6e3!#6qBA!s+$B!s+$C!#hm'!#Dc'!#he%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cpc4=!#`:&fQ4=!#Px'!$;x%!$:W$5bO2S5c!#__9fQ29Q48Q4=Q5b!#__%!sX%d!#__~!#__':!#__+!tE%e!|F+!#Yx95c!#cTW4=Q!#bt&5b!#`s$5f!v39!v&%5d!#bl%!#ba~!#ba+5eQ4;Q!#bVD5f!#bVRQ4HQ!#aO'4=!#aO+Q!#aJ-!#oZ<g!#oZ3!#a@5Q!#LlF!#e{c3bQ!#ieD1[!u;$j!#`#D!vH/S5g!#_|]!#_rC!#Gs;^Q!#^{/!#^ND!#Ej&h!#^I+!#L#$!#^I&!#^?6S5if0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V<S5!s1'e!sT$jO2S5kQ4mO3Q4nO3!#D+5l!wA,!#[rDz!#@be4v!#K=P!#B_4!#Yx$5m!#KV/S5n!#Yjc!#YJ+f3!#Y?,51!#Y3MS5of0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q57Q!#KKd!#JR'!yV$Q5kQ5?O3Q5@!yI,5EO3S5p!yD+!#I>CQ!#G$hO!xN+q!suC!#FHD!#Eha!z1%!#Eh+!#E;+r!z:VA!#E'$!#D{:Q!#D<+f5O3Q5]Q!#Cb05[!#CV%!#CCbS5s!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5t!#C4B>Q1Q!$#r&!sX$u!#C4~!#C46!tE%v!#@=Ct!#C4X>!#C4'1Q!#C4%w!#C49!v&$5u!#C4~!#C44v!#C4Iw!#C4`>!#C49!$2|<g!$2|3!#C45MQ!#@|HQ5hQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$Lz+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Gf4!#o0;5I!wsE!#;79!#^?T52O3!#[1$!#^-,!#>%f2!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5xO2S5y!#;%B@Q5x!#W7&!sX$z!#W7~!#W77!tE${!#82Cy!#;%X@!#W7+x!#;%%|!#;%9!v&$5z!#;%~!#;%4{!#;%I|!#;%`@!$9`/WN!#;'+!$F=9g!$\w$!#:l+I!$Fq$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l]!#5}I!$DU%gO2O3S5}!#;0;!yH@}!#vi1!#WoF!#Wl'f1!#h2'2gO2S5~!#v]&!$P=%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tK/g01X_S60O2S61!tO$eQ57!#Yl$!zH$!s7$!$RH%!s7$Q3<O2S6!t|%e!#<@M!#R?'5A!#u|8?Q!#uc5O3S63!#A[B!#<}$F!#<}-S64O4S65f1Q!$VcF!#u3h3!vf$6!#u3$67!#u34!y{G67!#=Yi!tm%cQ3pO3S68!t&$6!#=g2!#sg\66!#sg+c!#>f3!#TzV}!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$69!s-&:!#s0&5~Q69!}r'5:f4!$0@'5!$`l$3O2!#Uj+3!~8$!sK'5\!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#9W$!t^%62!%$H,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6;O2S6<!#AgBBQ6;!#Ag%!sX%=!#Ag~!#Ag6!tE%>!#>pB6<!#AgXB!#Ag'6;!#Ag$6?!#Ag9!v&$6=!#Ag~!#Ag36>!#AgH6?!#Ag`B!#Ag/YgQ1}Q20Q1}!$at%!$w]$i!$w]%!#Ad&O3!%-L-!$Tg6f0O2S6@!#V:$!s3%AO7i2E1!$rc$Eg01ZE!%>g'!#B3&1S6B!tK+!tH%!t7=6@Q6AO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$CO7!#Xd+i!s^A6Cp!$x/'f0!$Vv5h!$Vv%6DO1S6EQ!$VH'6D!s>%F!$Vs/gO2S6GO1S6H!sQ-G!sQ%IQ!$Ta0Q6EQ6FQ6HQ6I!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY53!#;cAo!|9$!#E754~!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$mt/!#DzT!xiH4Q!$DC2nfVp+01c!$DCN!xnYQ59Q5;f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Gf5!#Fj-J!$F2F!#\]Zo!#\G:5W!#[QZ!v+3!#BX-4!#BP%K!$6_'S6LQ1[Q3rQ6K!{f-3f4O2S6Mf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6N!sZ+^f5f6O2S6O!#ByR!#qf$!$wl6lO2O1S6Pp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6B!#9H$o!#;T+!%43&f!#;T$eO3S6Q!t>$!#:h,4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6RO2S6S!#C`BAQ6R!#C`&!sX$T!#C`~!#C`7!tE$U!#@iCS!#C`XA!#C`+R!#C`%V!#C`9!v&$6T!#C`~!#C`4U!#C`IV!#C``A!#rL8!%KN+!#@f24R!v>$I!$/d$Za!%}T$1[A!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2CQ4p!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6J!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!%1[,5O1O2O3S6WO3S6XQ!$YQm!$qM%!$Q4$LO2S6Y!t#&S6Z!#Z@h6YO3Q4{Q6!$vb&S6[!#De/!#q'a>!z#61Bf5!#;H%0Q6M!$hU'!#Ih$!&em$X!y,$MQ6O!$6:$6N!$636!$-RH>f0Q2kQ27Q!%ux'!#x6%1Q!%_33!s>%!%b\$!}G+<f]faO9!}K-!#xU~!#xU-!}Q8!$Z'%@O2S6\Q5B!}\'!sM26\!#c]8!}zD!$Ym$7O2f8!}L-4!~%H!sh/8!sh2!s2/!#D~,8Q5H!~=I!#DvY!}L%!#z?M!|lE!|4-!$Uk$!#z9`i2H4__x!#Tq$Hi2I4__x8!s4$!y+=5XQ!#Eu$!|W$5`O2!#E|,29!$TM$!%k&%f3!&iM$^f8f9O2!|c&O!&ib&5^!$8K$!#F8&5!#F8-6O2O2!&j4,7!xG$5!#F2;!$8~O!s+$H!s+$If0!}[21mO1O1!#bf1!%iu3m!}h66fYf]p!#c/+=!}r-!#Fp=Q1pQ!#FA43!#FA-zQ3{Q2{Q1sQ2~O!&:l+!s4$S6!%fi$!&2\>!%<h$!%<,+8!%<t$O3S6^!sc$vQ2~Q3lQ2}O3S6_!&0'1!#\x9f1O4!&0@5S6`O2S6aO2S6bO2g01\[g01]m!sb$Q2~fxg01_@p!#Ze&g!#@R'dg01`K!t2&!tS$BQ1[!t;$g01aTS6cQ18!#M<$d!#E>%dQ62!yD$nf1!#TRG!#5<=5C!$K\,!$K6,!#qs44o!#qs7e!#5?1!#qI$!#4T-m!#qn0f!s5/O!$wpw!$q2$!#n$I3cQ4;!#=B%58Q66O3S6g!#?Bh6gQ!$ww7!#?4WaQ!$ra7!v?;g!umM3fQ3eO3!uj+S6h!#p}e!{0$f!$TG$2Uf1Q5:!#TL$iQ1[Q6Mf1O2S6jQ1[Q55!#UB$k!$U%%69f4!s\%4Q6!s\&l!#pdN!#T^/m!#[O%1nQ!|\%8!&v6%!#T]$!~@$c!#pt/!#LmB2i2J2Hx!uk$J!s+$0!#O1G!#^k5lfTp+01a!$|0O6m!t=B!#^nU1n!vE'ofW!v1%!$vh`6nO8O5Q2{Q6]Q6bg01b>!#7l%4hQ4JQ!%Bg&p!%h|$!tY-d!#YX$oO4Q3MQ4JO1S6pO3S6qp!#6P%p+01Xftg01cXQ!s=&p!#6X3df!sB'O2Q6mQ6ng01f2!t?%6oQ6p!s1+!%WcI!$-]>!|}@^!#~g1!|g?!v5$[f0f0O2!{J%!%[3%O1!wX-!#QiB!%Z,L!#j[>!#aqD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#VD$g@S6r!ys6fQ3<O4Q6pO3f0O2g01hHQ2}!#^Y-!%JO3p,2HL!#<NB!#N62!#;T3!s+0!#So%4Q6f!#IT@!sO,4!#J10!#I3[!%4~W!$-r$1O2S6s!#<?Y6s!#Ts+30!#Ts&t!#9`'g01ia!sr7O5!#<ibt!#<ir6s!sr3!w3:6h!#XZ:6O6!$-HZ!s+$!#U?35XQ6ig01jES6uO2Q6jQ6k!s<$lf7!#TxS>f0Q5X!#EY%,1Sf7!#<s$7!&2V%g01jbS6vO!#t<$!sQ'!$xn+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&0:&!sH-d!sj2n!sH361!sj2!#L&'!sk,l!sI$6uO2!s$/Q!#lN%f7!#>i$6p!#lHQQ!#493!#K5%4!#4P2,1SQ6v!s>4!&5A/!sC5i!sC?!$Xs&2_!sC5!&3z-!s`5!&3\&60!s`6!&2t-!#6N$!s$1f1O2eQ6rg01kf!%Z'>!sO$O:!#Aw-O8Q2{Q6^Q6aQ19Q1xQ6r!#OGIgO1O8Q6dO2O1g01m!$[9+ip+01j!#O++f1frf1f0O2O6!#CD/6^e!tM$_Q6`g01n!$\,$!wx%!%~D1flO6!#P=$g01oa!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4ep+01[!s3$!&'vN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b`$hi2i3Ha!sy%ii2j3HS!%{z$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L136 & L128 & L208 & L112 & L120 & L48 & L40 & L32 & L104 & L8 & L16 & L192 & L200
                      & L24 & L144 & L176 & L168 & L160 & L152 & L184 & L88 & L80 & L72
                      & L64 & L56);
  unfold cell in L96, L136, L128, L208, L112, L120, L48, L40, L32, L104, L8, L16, L192, L200, L24, L144, L176, L168, L160, L152, L184, L88, L80, L72, L64, L56;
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
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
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

Definition mpcL (ml : Z) : word :=
  if 3 <=? ml then ((waddr! (AddrA.f_deflate_fast + 0x33c)) : word)
  else ((waddr! (AddrA.f_deflate_fast + 0x834)) : word).

(* FRETL and the result a0 = ml (var 35) as pins: S = var 32, SP = var 33 *)
Definition TPINSL : list (Z * expr) :=
  [(2, EVar 33%nat); (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (19, EShr (EAdd (EVar 32%nat) (ELit 172)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 160)) 3); (24, EAdd (EVar 32%nat) (ELit 180));
   (22, EAdd (EVar 32%nat) (ELit 5900)); (9, EAdd (EVar 32%nat) (ELit 152)); (23, EAdd (EVar 32%nat) (ELit 96));
   (26, EVar 32%nat); (25, EAdd (EVar 32%nat) (ELit 172)); (27, ELit 2147450880); (10, EVar 35%nat)].

(* match_length's shadow byte, &match_length (SP + 208), the six reloads *)
Definition TRDSL : list (option expr) :=
  [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EAdd (EVar 32%nat) (ELit 128));
   RVal (EAdd (EVar 32%nat) (ELit 144)); RVal (EAdd (EVar 32%nat) (ELit 140)); RVal (EAdd (EVar 32%nat) (ELit 88));
   RVal (EAdd (EVar 32%nat) (ELit 80)); RVal (EAdd (EVar 32%nat) (ELit 5888))].

Local Ltac ret_fin HDI HAF ks :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    di_fwd HDI M ks; af_fwd_rec HAF M;
    exists R, M; split; [exact Hms|];
    split; [eq_DI; reflexivity|];
    split; [the_AF|];
    split; [intros a0 w0 v0 Hc Ha1 Ha2;
            repeat (apply cell_write_other;
                    [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                    | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
            exact Hc|];
    split; [unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr | fr_weak Hfr]
  end.

Lemma lmret_blkL : forall regs m1 m X ml,
  DI m1 m X -> AF m -> SPLL m -> FRETL regs -> getr regs 10 = zw ml -> 0 <= ml <= 258 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x800)) : word) m s6a_rom)
           (mkst R (mpcL ml) M s6a_rom)
    /\ DI m1 M (set_match_length X ml) /\ AF M
    /\ (forall a (w : nat) v, cell s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M a w v)
    /\ IREGSL R
    /\ (forall r : reg, reg_in r [1; 5; 7; 11; 17; 28; 30]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_6 ()) [] "#9&2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4g020ig000SS10g00<MS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1!t9$BQ1Bg002]S1Cg004=S1Dg005;S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1Fg007gS1Gf3f2f1O<g021US1H!s]:Q1FQ1Gf3O8g022iS1I!sO%5flush!sI$f4O4g024;S1J!sC%2spf7O3g00G2S1K!uX$25NS1Lf8g026OS1MQ!vb$;oS1N!vP$!vu$OO1S1Pg0272S1Qg027NS1RQ15Q1PO2dO3O2g00M[S1Sf4O1!t1$9?S1Tg00JCS1Ug00l3S1Vf5O2S1WQ1Uf5Q!t0&1Q!wB%X!v|%YO2O2f5Q!v\H!u}&9f8f7O<Q!t?$9ZS1Zg00:[S1[!t3'!s%/1!s+1!s//!s5+!s8%!yE&\O1S1]O1S1^O1!s$,S1_!s,%`!s</!s9%a!tG:1Q!sT7b!tu=!s/%_!sZ3!s^%cg00=2!v:=O6S1d!v_1g00>CS1eg00>`S1f!sV$O1!tO$!{}$gO2S1hf9f8O;!vo%@?S1i!wSM:f9g00APS1jf8O1g00BjS1k!s2&DBS1l!s2&EZS1mf8O1O?Q1TQ1KQ!|I$GLS1nf8O1Q1n!tm&O3!sG/HfS1o!sG%o!sG-KQ1DQ1f!s?%!uO'O3O2O2O2g0281S1pQ1>!s%$pQ!}p$!uX$28KS1qQ1[p,3RNGg029SS1rp,2fxf>Q1MQ1<!wh7!yM51!s%4!vr$sO1S1tO1S1u!x#%v!x61w!xG3xQ1QO3S1yf<g02:TS1zO5Q!ta'1g02;gS1{f:O1f0Q1zO5O4!v@$!|CN=f0g02=BS1|f;f:O2!|O$Q!#3yB0O8S1}!sP$Dg01HRS1~!s1$2>cS20Q1[f?f2f1f0O5Q!~X$J_S21!si&!vc5OO1S22O1S23O1S24O1S25!u|$26O2S27f3O2S28!sr%K<S29f4g00KYS2:f3O1O2!t&$O2S2;Q!tO%6f5f4f3O5!#7K$!#7Q%2<!s/%i201vpB1120i211w!s1$1i221a!s1$2!y'%?eS2=!#67+1O3S2>Q16Q15O1S2?Q1Kg01BeS2@g02A9S2Af0g01PGS2BQ2?!yN$!#5<$3O1!x?%2CQ!sB3!ug$D!sE&E!sE41!#47,2FO1S2G!sR&H!sR7!st$I!t=&!sG78O1S2J!t^+K!sJ4!w\$!t8%LO1S2M!sR+N!sR71!sR&!x5$P!sR+Qg017`S2RQ2?!};$!s$-S2S!}F$B@S2TO3S2U!}r$=Q1Lf3f1O2S2VQ1Lf@f1O2O3!w{'31r!we$!~/&O2O2i241MpB0124O2i251R!s3$5O2f0Q1ZQ1[Q1aQ1bQ1cQ!#5_2Q1h!{]$;!{1$!#56M=f<Q1jf;O1Q1k!s,%l!s,%mf;!#4z/Q1n!s?%!#4u5Q1o!sB%!#4p6;!#4p6!tvS>f=Q1jf<!tv%!s,$l!s,%mf<!tv4<!tv><!tv;<!tv5Q!#6a6Q!#6\,!#4t'BQ1yf@Q!#500Q1{f>!#5']Af0Q1|f?f>!#4~'!#4Z%Q1~Q1D!#3#%C!#4P'!~s'!~n%!~i%!~d+Q2>Q2?Q!z_+!zV%D!zV/!zQ3!zL'!zG/!w{N@f?Q1jf>!w{%!s,$l!s,%mf>!w{4?!w{>?!w{;?!w{7!s{-@!s{>@!s{;@!s{3!xvMFQ1yfD!xv6B!xv^E!xv%CfB!xv@G!xv_H!xvS!w$'B!w$>C!w$;C!w$5!s]-D!s];D!s]1!w]MJQ1yfH!w]6F!w]^I!w]%GfF!w]@K!w]_L!w]YofF!vb;G!vb1g02B`!#9RCIfHf=!#KZ%2CeS2W!sY/f!#Nn%1pfHO8!sK%E0S2XQ1[!sB%fH!v}$g02F:S2YfHO1!s5%GQS2Z!sM'p!sM+0b<S2[!tY+fI!yo$g00dUS2\!sz%g02HZS2]!z2%2\fIg00neS2^p,1pO1Q1hO3!#RW$eYS2_!uy$A!sw&0O1g00f2S2`Q1@O1S2aO3O1S2bQ!sP'fKf1O1Q!s?%!#=N&61x!wL$6!wL,!#3z&!v22J!v2+I!v2$Q!v,%!s=$fI!z+%2YfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!|VMOQ1yfM!|V6K!|V^N!|V%LfK!|V@P!|V_Q!|VR!x;2L!x;+K!x;/M!x;$L!x;+L!x;/M!sV$L!x;5M!x&+M!x;3M!x;AO!x;H!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!z#MSQ1yfQ!z#6O!z#^R!z#%PfO!z#@T!z#_U!z#S!wq$P!wq$O!wq+P!wq/Q!wq$P!wq5Q!w`+Q!wq3Q!wqAS!wqF!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!yHMWQ1yfU!yH6S!yH^V!yH%TfS!yH@X!yH_Y!yHSYfS!w\/U!w\$T!w\5U!wK+U!w\3U!w\AW!w\D!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!y#M[Q1yfY!y#6W!y#^Z!y#%XfW!y#@\!y#_]!y#S!wP$X!wP$W!wP5Y!w?+Y!wP3Y!wPA[!wPB!t61Z!s}+Z!t63Z!t6A\!t6>!x^M_Q1yf]!x^6[!x^^^!x^%\f[!x^@`!x^_a!x^S!w;-\!w&+]!w;3]!w;A_!w;@!sh$^!sy3^!syA`!sy<!x4McQ1yfa!x46_!x4^b!x4%`f_!x4@d!x4_e!x4S\f`!v~3a!v~Ac!v~>!sf$b!sfAd!sf:!wdMgQ1yfe!wd6c!wd^f!wd%dfc!wd@h!wd_i!wdUd!vkAg!vk:fV!#^bOgffQ1jfeO1Q1k!s,%l!s,%mfe!#^b%g00QOS2cQ1[fgg00RRS2d!ti'!#kX$g00SZS2eg00T9S2f!s8$TXS2g!ve$jffO1O2g00UjS2h!s:/O7!vS$!t'+W<S2i!t'-!$#O'2jQ2e!s%$f!s6%kQ!t+&k!sp%Q!t#&k!t#9XBS2l!t#&2jQ!se,l!se1l!se-g00YHS2m!sj'ZSS2n!sj%!vm&1SQ1m!sX$6!sV%[YS2o!sV$!sH$!sD'4!sD%\bS2p!sA23!sA%^>S2q!x#Mhfg!sg'<g00_SS2r!sK$!vx&!u~&!uF&!sQ'5!z4,!#5lNlQ1yfj!}-6h!}-^k!}-%ifh!}-@m!}-_n!}-S!yE$iQ!{F3!z6'!yJ'jfh!yJ/!s5&!z1/jQ!{,+!z+0kfi!zk1i!s`6!zf:!s`0l!s`0m!s`&!z\7i!z\&Q!zW%j!z<+i!zW&Q2p!s<2!#8`$!zMNkfj!sb'<Q!zH-i!zH%!s,$!u$$!sL'!zH2!us'k!vU<j!vU1j!vU3k!vU<!s`0l!s`0m!s`&!vU7j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!}uWpQ1yfn!}u6l!}u^o!}u%mfl!}u@q!}u_r!}uXm!yZ<l!yZ1l!yZ3n!yZ<m!yZ1m!yZ3n!yZ9m!yZ1n!yD+m!yZ-!s<1!yZTofn!sb'!yZ0m!yZ%!s,$!u$$!sL'5!}/7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!|KUtQ1yfr!|K6p!|K^s!|K%qfp!|K@u!|K_v!|KXq!xv<p!xv1p!xv3r!xv9q!xv1r!x`+q!xv-!s<1!xvTsfr!sb'!xv0q!xv%!s,$l!s,%!sL%5!{g0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$l!s,%!sL%5!{'SxQ1yfv!{'6t!{'^w!{'%uft!{'@y!{'_z!{'S!x:$u!x:9t!x:1v!w|+u!x:-!s<1!x:Twfv!sb'!x:0u!x:%!s,$l!s,%!sL%5!zG-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0v!te%!s,$l!s,%!sL%5!ywQ|Q1yfz!yw6x!yw^{!yw%yfx!yw@}!yw_~!ywS!wj$y!wT+x!wj-z!s<+y!wjW{fz!sb'!wj0y!wj%!s,$l!s,%!sL%5!yO+pf{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$l!s,%!sL%5!y4Np+01AQ1yf~!y76|!y7]p+01@!y:%}f|!y:?p+01B!y=^p+01C!y@Spf}!w[+|!w[V!uU%~Q1mf}!w^3}!w^%!s,$l!s,%!sL%5!y$&!t5QA!t:$Q1mf~!t83~!t8%!s,$l!s,%!sL%5!xnPEQ1y!vd$!xq5!tO$!xtaD!xt$!xT$!st%!xzBF!xzbG!xzS!wUQC!u@$Q1m!v9&!$4i%0`eS2s!sG$O1Q1T!sz&!s6+Q2[g00cCS2t!t1@!t#&BO1O8!v\$!si%!#g,%!wl%!$P4'FO2S2uQ1F!#bb3p+01E!#qZ@!y^,!tt+k!s0+l!s0+m!s0&!yjRI!yj&G!yj9E!yjaH!yj+F!st%!yjBJ!yjbK!yjO!sL%f0Q!x~%E!x~2F!x~'Q!xyIE!xy'!up$F!xy/FQ!xl=H!#wHB!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#s]>!zL1G!zL+G!zL+G!zL+G!zLTM!zL&K!zL9I!zLaL!zL+J!st%!zLBN!zLbO!zLW!x],I!x]RI!x]'K!uY$!x]/J!x]>L!#y<B!tNKJ!tN'!}A%!tN/K!tN>M!#ui<!z'1K!z'+K!z'+K!z'+K!z'TQ!z'&O!z'9M!z'aP!z'+N!st%!z'BR!z'bS!#5QX!xKKL!xK'!uD&!xK-N!xK>P!#{6A!wF%!sf=Q!#{6:!y11O!y1+O!y1+O!y1+O!y1TU!y1&S!y19Q!y1aT!y1+R!st%!y1BV!y1bW!y1Y!wc$Q!wc>T!wcIR!wc+R!wc+R!wc+RO1O5g00lQ!vbC!$xZ'ra!vo/,2HH!v^&TQ1UQ1F!sD$O2Q1U!s0$g00mlS2vQ2j!$hQ+2O!#{H$wO1S2xO2S2yO2S2zO2S2{!ss-Vp,1SO2S2|Q1UQ29p,1S!$le3!$w$02IO1S2}O1S2~O!$u:230O2S31Q!t=$32O2S3!|Y$1Tg00nIS34Q1V!#v:'!u;$Q29!#vK,e!u=$!$Yd'2S35O2!su$O2S36!u1/!#l2'!sm,!#lC&!s[07!s[1l!s[3l!tJ1o!tJ-8!sm-9!sm1^!sm3!$&i,!s[,:!s[1n!s[3!s7&!$l9,MO1S3;!vk%<!sp-=!sp/g0102S3>!yV$!sv-!s8+!t'$:g00L9S3?!$w-$i;Q1m!uS'!uU$@O1S3Ag00jV!sA/S3BO2S3CO2S3D!tO+E!tL/18S3F!tL,34!tL$!s8'!#g8$g00gb!tA3GO2S3H!s{+IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3P!#6K%{Q3P!#5<OZ!#5<%X!#5<8V!#5<`Y!#5<'W!st%!#5<A[!#5<a\!#P^R!vN%TQ33Q3O!vWP^!vW&\!vW9Z!vWa]!vW+!v6$Z!vWC_!vWb`!vWR!vN&TQ36Q3N!vWPb!vW&`!vW9^!vWaa!vW+_!st%!vWBc!vWbd!vWS!vN%TQ37Q3M!vWPf!vW&d!vW9b!vWae!vW+c!st%!vWBg!vWbh!vWS!vN%TQ39Q3L!vWPj!vW&h!vW9f!vWai!vW+g!st%!vWBk!vWbl!vWS!vN%TQ3:Q3K!vWPn!vW&l!vW9j!vWam!vW+k!st%!vWBo!vWa20!vWS!vN%TQ3=Q3J!vWO22!vW%20!vW9n!vW`21!vW+o!st%!vWA23!vWb4!vWS!vN%TQ3EQ3I!vWP6!vW&4!vW822!vWa5!vW'23!st%!vWB7!vWb8!vWSEQ3Ig02Ibp!#LvcUQ1VQ1G!#Ft$1GQ1FO!%>1$K6!t'i!sN'O2S3QQ1U!s6'Q2DO2S3R!t;$LN!t;]A!t;'g02MdS3SQ2u!#O8+Q!#O3-2}O1S3TO1S3UO2S3VO2S3W!tP$O7!tPU!#OA4!#O>$uO1S3X!#O42Y!t~,S3Z!$zo$PSS3[!#lk'3YO2S3\!s-&]!|%$[p,1Sg01jbS3^O2S3_!s=%!#OM+35O2S3`!s='!#Nu-S3a!s='!#NW&38O2S3b!s='!#N#-S3c!s='!#Ma%g01X_S3dO2S3eQ3[!#M&,!#L@$fO2S3gO2S3!sf$iO2S3jO2S3kO2S3lO2S3m!sz$]Q3l!~@P>!~@&<!~@9!%CDX!wJ%+02=!~@+;!st%!~@'H!sa@f0O8S3n!~d9?!~db@!~dS!vr%TQ3_Q3k!v{PB!v{&@!v{9>!v{aA!v{+?!st%!v{&!vW;C!vWb!%9KR!vN&TQ3`Q3j!vWPF!vW&D!vW9B!vWaE!vW+C!st%!vWBG!vWb!%7+R!vN&TQ3aQ3i!vWPJ!vW&H!vW9F!vWaI!vW+!s5$F!vWCK!vWb!%5~R!vN&TQ3bQ3h!vWPN!vW&L!vW9J!vWaM!vW+K!st%!vWBO!vWbP!vWS!vN%TQ3cQ3g!vWPR!vW&P!vW9N!vWaQ!vW+O!st%!vWBS!vWbT!vWS!vN%TQ3eQ3f!vWPV!vW&T!vW9R!vWaU!vW+S!st%!vWBW!vWbX!vWSeQ3f!xP$!#>KB!uD$!%?g&QdS3o!v\$O!%?R%S;S3p!u;&!%$c$3^!vP%!s=,!#CK/!sB4i!sB>!#CU,!sB4!#CZ,!sB4!#jB&3d!x+&D!s%$U!#C`+f1O2S3q!#i{$f2!s5%rQ3DO2S3sQ34Q1Vf2O2S3tg02THS3u!t,&[f4f3O4!w1%S3v!w:+000i274len'!wH$7i282P!s2%!v^&UTS3w!tu,!$4|&GO2S3xQ21!w9%O2S3y!u/$g02VdS3z!w9,!uA-F!uA0{!s:$rQ3HO2S3|Q!tg1!t_%!tY/X@S3}!we53!vi$}!w&5!s?0!#GG/3!vL%Q!#ko$~!sK&W!#lJ,3G!zY'!zS,!s$3!}sP[!}s&Y!}s9W!}saZ!}s+X!st%!}sB\!}sb!%-ZR!}9%X!x~%!{]+Y!}49Y!}4>Y!}4>Y!}4>Y!}4>Y!}4;3qQ3sQ3tQ!|X+^!|X040!zo>Q!|E+YQ3xQ!|,&Q!|$%Y!|$/3{Q3|Q!ssB}!v853!s?0!{_9Y!{_4!{T'Z!{TT!vQ-Z!x$9Z!x$>Z!x$>Z!x$>Z!x$>Z!x$M_!x$11!x$HZ!x$5Z!x$61!x$EZ!x$;Z!x$;Z!x$<[!x$P!#4TO_!#4T%]!#4T8[!#4T`^!#4T'\!st%!#4TA`!#4Ta!%6PR!yn+\!{E9]!{E>]!{E>]!{E>]!{E>]!{EMb!{E12!{EH]!{E5]!{E62!{EE]!{E;]!{E;]!{E<^!{ER!vO-^!wg>^!wg>^!wg>^!wg>^!wgMc!wg13!wgH^!wg5^!wg63!wgE^!wg;^!wg;^!wg<_!wgN!#4+Oc!#4+%a!#4+8_!#4+`b!#4+'`!st%!#4+Ad!#4+ae!#4+Z`!{+>a!{+>a!{+>a!{+>a!{+Mf!{+14!{+Ha!{+5a!{+64!{+Ea!{+;a!{+;a!{+<b!{+P!vM-b!wI>b!wI>b!wI>b!wIMg!wI15!wIHb!wI5b!wI65!wIEb!wI;b!wI;b!wI<c!wIL!#3MOg!#3M%e!#3M8c!#3M`f!#3M'd!st%!#3MAh!#3Mai!#3MZd!zf>e!zf>e!zf>e!zfMj!zf16!zfHe!zf5e!zf66!zfEe!zf;e!zf;e!zf<f!zfN!vK-f!w'>f!w'>f!w'Mk!w'17!w'Hf!w'5f!w'67!w'Ef!w';f!w';f!w'<g!w'J!~iPk!~i&i!~i9g!~iaj!~i+h!st%!~iBl!~ibm!~i[h!zH>i!zH>i!zHMn!zH18!zHHi!zH5i!zH68!zHEi!zH;i!zH;i!zH<j!zHL!vI-j!ve>j!veMo!ve19!veHj!ve5j!ve69!veEj!ve;j!ve;j!ve<k!veH!~,Po!~,&m!~,9k!~,an!~,+l!st%!~,A30!~,a31!~,[l!z&>m!z&L32!z&1:!z&Hm!z&5m!z&6:!z&Em!z&;m!z&;m!z&<n!z&J!vG-n!vGM3!vG1;!vGHn!vG5n!vG6;!vGEn!vG;n!vG;n!vG<o!vGF!}IO33!}I%31!}I9o!}I`32!}I'30!st%!}IB4!}Ib5!}IZ30!ydM6!yd1<!ydG31!yd431!yd6<!ydD31!yd:31!yd:31!yd;32!ydFg02YT!#3x&g02Zng02[I!s8'!}L$g02\[!s83]i!s\-^nQ2Bg02`DS4=g02aHg02bLQ1<g02c2O2O1Q2RQ4=O1O3!vD$g02d?!sw%1g02eX!s2&!td%fIO3!uZ%!yR+2g02g0S4>!%iV&!s%/kO1S4?O1S4@O1S4AO1S4BO1S4CO1S4Dg02h@S4EO5!sv-Q4EQ!sA$iPS4F!%8`'!sF'3Q4>Q4DQ!s\13!s\%Q4FO!$t]O38!}?&6!}?834!}?a7!}?+5!st%!}?B9!}?b:!}?R!tG+5!vt86!vt-!wb%!&m35!u^$!v<%!s_+8Q29Q27!$J10]O1S4GO1S4HO1S4IO1S4JO2S4KQ4D!$M,'5!soD2J!$Je'2S4LQ4D!$sc32PO1S4MO1O1S4NO2S4O!t#A;O1S4!s[$QO2S4R!s{-3<O2S4S!tgF!$Lc%\O1S4TO1S4U!tO%V!s,%WO2S4X!t}125O1S4YO2S4Z!t0:!tN%[!u]711Q!t2%!v''\!sj:!uz%]!sj8!vO%!wT$^!tw%!&nJ$4`O2S4a!un=4H!tC%b!s}44I!sh%cO2S4d!sh=23!sh%e!tg;1Q12Q!$PI12S4f!wS>:O1S4gO2S4hQ4DQ!$zT'!s%;2!&jP1!s$%S4iO1S4j!ut>V!tZ%k!vs=!$R]%2Q!$zk$S4l!u?3m!u?>8O1S4nO2S4o!t1$G!sR>9O1S4pO2S4q!uk-!%yp$4r!y';!we$s!u6%g02j\S4t!yz8!&tZ'S4uO2S4v!$VD%4rO2S4wO2S4x!us4!s%C4iO1!s$=S4y!s,%zO2S4{!}4G!&vP+2S4|!uM%Q!uH,!~8%}Q!t~%~Q!t$$50!xP>GO1S51O2S52!yaH!s%5!uZA!s$%S53!#3bIsO1S54!sZ%!&o>$56O2S57Q4DQ4}!xU;`O2S58!ze-!s\%9!tDG1!&pd$5:!t|,;O2S5<!#4=9!#7B+S5=O2S5>!td;YO2S5?!sm14_O1S5@O2S5A!tlGt!t;,BO2S5C!#6[14O1S5DO2S5E!xU>lO1S5FO2S5G!~&>2!sO&H!x$/IO2S5J!t&:!u?%K!vH:!vq/LO2S5M!sm;!u7$N!x-/!uc$!#:p=!y4$2S5P!s[-4JO2S5Q!vu>;O1S5RO2S5S!yg$v!#>I-!sO-3;!t+%T!uP:11Q!vD1UO2S5V!%{z0!s$G!#COO=!#CO%;!#CO89!#CO`<!#CO':!st%!#COA>!#COa?!#COZ:Q!#B,>;Q!#Af$!#AE3;Q!#A&$!#@v3;Q!#@A$!#@,3;Q!#?z$!#?Z3;Q!#?O$!#>y3;Q!#>i$!#>P3;Q!#>@$!#=n3;Q!#=[$!#<v3;Q!#<f$!#</3;Q!#;t9;Q!#;a$!#;T3;Q!#;I$!#9Z3;Q!#9;$!#8q3;Q!#8^$!#7^3;Q!#719;Q!#6~$!#6r3;Q!#6H$!#5}3;Q!#5r$!#5^3;Q!#5<$!#5$3;Q!#4m$!#4=3;Q!#42$!#3g3;Q!#3\$!#3P3;Q!#3@$!#343;Q!~y7;Q!~i%!~AY!t,-<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\;<!z\8<!z\\!#9uOA!#9u%?!#9u8=!#9u`@!#9u'>!st%!#9uA!%mCa3C!#9uZ>!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y;?!}y8?!}y^!t'-@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA;@!zA8@!zAZ!#9:O!%y[%3!%y[83A!#9:`!%y['3B!st%!#9:A!%y[a3G!#9:ZB!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^;C!}^8C!}^\!t%-D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~;D!y~8D!y~X!#8\O!&+M%3!&+M83E!#8\`!&+M'3F!st%!#8\A!&+Ma3K!#8\ZF!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C;G!}C8G!}CZ!t#-H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc;H!yc8H!ycV!#7~O!&6#%3!&6#83I!#7~`!&6#'3J!st%!#7~A!&6#a3O!#7~ZJ!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$;K!}$8K!}$X!s}-L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH;L!yH8L!yHT!#7HO!&?D%3!&?D83M!#7H`!&?D'3N!st%!#7HA!&?Da3S!#7HZN!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e;O!|e8O!|eV!s{-P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,;P!y,8P!y,R!#6jO!&H}%3!&H}83Q!#6j`!&H}'3R!st%!#6jA!&H}a3W!#6jZR!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J;S!|J8S!|JT!sy-T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj;T!xj8T!xjP!#64OY!#64%W!#648U!#64`X!#64'V!st%!#64AZ!#64a[!#64ZV!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/;W!|/8W!|/R!sw-X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO;X!xO8X!xON!#5VO]!#5V%[!#5V8Y!#5V`\!#5V'Z!st%!#5VA^!#5Va_!#5VZZ!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l;[!{l8[!{lP!su-\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x4;\!x48\!x4L!#4xOa!#4x%_!#4x8]!#4x``!#4x'^!st%!#4xAb!#4xac!#4xZ^!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q;_!{Q8_!{QN!ss-`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq;`!wq8`!wqJ!#4BOe!#4B%c!#4B8a!#4B`d!#4B'b!st%!#4BAf!#4Bag!#4BZb!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{6;c!{68c!{6L!sq-d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV;d!wV8d!wVH!#3dOi!#3d%g!#3d8e!#3d`h!#3d'f!st%!#3dAj!#3dak!#3dZf!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs;g!zs8g!zsJ!so-h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;;h!w;8h!w;F!#3-Om!#3-%k!#3-8i!#3-`l!#3-'j!st%!#3-An!#3-ao!#3-Zj!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX;k!zX8k!zXH!sm-l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx;l!vx8l!vxD!~PO41!~P&o!~P9m!~P`40!~P+n!st%!~PA42!~Pa43!~P[n!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=;o!z=8o!z=F!sk,40!v]:40!v]:40!v]:40!v]:40!v]:40!v]:40!v]:40!v]:40!v]:40!v]:40!v]740!v]B!}rP5!}r%43!}r841!}ra4!}r'42!st%!}rB6!}rb7!}rZ42!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz;3!yz83!yzD!si-4!vB;4!vB;4!vB;4!vB;4!vB;4!vB;4!vB;4!vB;4!vB;4!vB84!vB@!}<P9!}<&7!}<95!}<a8!}<+6!st%!}<B:!}<b;!}<[6!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_;7!y_87!y_B!sg-8!v#;8!v#;8!v#;8!v#;8!v#;8!v#;8!v#;8!v#;8!v#88!v#>!|^P!%Zs%4!%Zs84!%Zs`4!%Zs'4:!st%!|^B!%Zsa4!%ZsZ4:!yD;!%V>:4!%V>:4!%V>:4!%V>:4!%V>:4!%V>:4!%V>:4!%V>74!%V>>!se0!%QF:4!%QF:4!%QF:4!%QF:4!%QF:4!%QF:4!%QF:4!%QF74!%QF<!|$P!%P~%4!%P~84!%P~`4!%P~'4>!st%!|$B!%P~a4!%P~Z4>!y%;!%LN:4!%LN:4!%LN:4!%LN:4!%LN:4!%LN:4!%LN74!%LN<!sc0!%GV:4!%GV:4!%GV:4!%GV:4!%GV:4!%GV:4!%GV74!%GV:!{JP!%G6%4!%G684!%G6`4!%G6'4B!st%!{JB!%G6a4!%G6Z4B!xf;!%B^:4!%B^:4!%B^:4!%B^:4!%B^:4!%B^74!%B^:!sa0!%=f:4!%=f:4!%=f:4!%=f:4!%=f:4!%=f74!%=f8!zlP!%=F%4!%=F84!%=F`4!%=F'4F!st%!zlB!%=Fa4!%=FZ4F!xK;!%8n:4!%8n:4!%8n:4!%8n:4!%8n74!%8n8!s_0!%3v:4!%3v:4!%3v:4!%3v:4!%3v74!%3v6!z6P!%3V%4!%3V84!%3V`4!%3V'4J!st%!z6B!%3Va4!%3VZ4J!x0;!%-~:4!%-~:4!%-~:4!%-~74!%-~6!s]0!%&-:4!%&-:4!%&-:4!%&-74!%&-4!yXP!%%f%4!%%f84!%%f`4!%%f'4N!st%!yXB!%%fa4!%%fZ4N!wm;!$}6:4!$}6:4!$}674!$}64!s[0!$x>:4!$x>:4!$x>74!$x>2!xzP!$wv%4!$wv84!$wv`4!$wv'4R!st%!xzB!$wva4!$wvZ4R!wR;!$sF:4!$sF74!$sF2!sY0!$nN:4!$nN74!$nN0!xDP!$n-%4!$n-84!$n-`4!$n-'4V!st%!xDB!$n-a4!$n-Z4V!w7;!$iV74!$iV0!sW0!$d^74!$d^-!wfP!$d>%4!$d>84!$d>`4!$d>'4Z!st%!wfB!$d>a4!$d>Z4Z!vt8!$_f-g02k9!ug'g02lL!v$C!'y]3!v5%!'|D$O!,vY%g02m`S5Wp,1SQ4nO2S5XQ1VO3g02n@!sp&3HWF!xu%1U!&@?+4P!&@3$YO!,|8-!'~=$!s5'Q!&LJ75Y!&@q+Z!s,%[!&^g$g02oO!tD;3O!,xQ-2Q34!s5,!&Mn&pO2S5\!sq%30^!sq8VQ3B!se%3B!s^'gO2S5]O2S5^O2g01ES!v}^Q2f!,D#&g01FjS5_g01GUS5`!sA-!u8&V!uR'O2S5ag01GmS5b!zX&5`Q2:Q34g01I1S5cQ2f!+Hy$6?S5d!{$$VO2S5!,LO'!vG+!sD&!t%,fO<g0142S5gQ3@O1S5h!v+'AO2S5ig031l!xv-jQ!+PN$1V!s7$!s1&5XO2S5k!{I+000S5lg014WS5m!&R:'5n!uS&2jO2S5o!so'r!ul+4wO2S5p!si'q!s/'r!sQ&!s_%sg015?S5tg015[S5u!t0%f1O3pB0000i292Ha!|b$9S5vQ5sQ5t!t<'!t1$w!}E-9S5xQ!tu%2xO2S5yQ!tj+2x!tj+2yO!'Jc%S5z!s/'{!t&&!tR%2x!tR,!tL'|!tL0!sk,!tI'}!tI&!z+%~!tI,4g!tI+5]!tI+6!v~'61!tI04g!tI462!tI0!sk,!tI&63!tI&3UO2S64!tI,3U!tI+3V!tI,!'<H%S66!tI03U!tI57!tI0!sk,!tI'8!ul'pO2S69!ul-p!ul,\!tI,!&wq%S6;!ul1p!tI5<!ul1\!tI3=g032]S6>Q4v!x|%6?!tK'vO2Q5w!s4'xO!'PD/S6@Q6>Q!&XC&6A!sN'}O2S6B!s_-~!s_3Cf3Q5dg016YS6Dg017?S6EQ!{8&O2Q5oeS6FO1S6GQ6:f6Q!s3%HQ65f9!s3&IQ60f<!s3&JQ5zf?!s3&KQ5qQ2Rg018@S6LO1g004[S6MQ!s3%19hS6NQ1D!s3$:FS6O!s3'=RS6Pg01;HS6Q!s;'<3S6Rg01<RS6SQ6Sg01=2S6Tg01>6S6U!-J@$?gS6V!#3u'6Wg01ISS6XQ!s<&!#3m'6YO4g01A1S6ZO7g01AQQ!t;&Q6TO2S6[g01B3f0f2Q5dQ2@g01CES6\O2S6]Q1K!s9&ef0f2O2Q6\O3dg01DQ!tM%f1O3O4S6^i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q5af0i2=7__arith!s<$=i2>8__sat220!s8$>i2?!s8&18!s8$?i2@!s8'6!s8$@i2A!s8'4!s8$Ai2B!s8'2!s8$Bi2C!s8&09!s8$Ci2D!sJ'!t:%Di2E!s8'1!s8$E!sb'F!s>'3!s8$F!t4'G!s>'5!s8$G!t^'H!s>'7!s8$H!u0'I!s>'!tR%I!uZ'J!ul'!tF%Ji2K4cstr!s4$KO4Q5_Q5`!,Wd+eQ4DO1S6_!}h&!#<|&N!&_B$6`O2S6aQ!#:V3Q5c!#:84fQ6_Q6`!#:A%6`O2O<Q5hQ5iQ5jQ5lQ5nQ5rQ5vQ5xQ5yQ5{Q5|Q5}Q5~Q61Q62Q63Q64Q66Q67Q68Q69Q6;Q6<Q6=Q6?Q6@Q6AQ6CQ!|o$Q!|h$Q!|a$Q!|Z$Q!|S'!|A$Q!|I&Q!|D&Q!|?&Q6P!zx,RQ!|'$Q6TQ!{y$Q6YQ!{d+!u8$4Q6ZO7Q6[Q6^!vd$:!s+$;!s+$<Q6af!xc%=!wI%!wg%!x,%!xK%!s+$B!s+$C!s+$D!s+$E!s>-F!sP-G!sb-H!st-I!t--J!s+$KO4O@g01J:g01KAS6bg01K]S6c!|`$DO2S6dQ2fg01L=Q3Y!#@{$2sp!#A$0O6S6eg01MPS6f!s`%Q1VQ1VO4S6gO4Q6bQ6d!x\+6eQ6gO4O2Q3ZQ!+<jY4!'M0%4!'M084!'M0`4!'M0'4d!st%!#J<A!'M0a4!'M0S!+<F[4!'Dv%4!'Dv84!'Dv`4!'Dv'4h!st%!vWB!'Dva4!'DvS!+<F[4!'=H%4!'=H84!'=H`4!'=H'4l!st%!vWA5!'=Ha5!'=HS!+<F[5!'6V%5!'6V84!'6V`52!vW'50!st%!vWB!'6Va5!'6VS!+<F[57!vW&5!vW853!vWa6!vW+4!st%!vWB8!vWb9!vWS!+<F[5;!vW&9!vW97!vWa:!vW+8!st%!vWB<!vWb=!vWS!+<F[5?!vW&=!vW9;!vWa>!vW+<!st%!vWB@!vWbA!vWS!+<F%58Q!-|B,!tX$!'<O$!t-%!t'&!-jG%2j!-j2$6hO2Q1SQ27O1S6i!sW=1NQ54O1S6!s_'k!s_%4tQ5Q!#Pc%lO1S6m!sj@1tO1S6n!sj&o!sj,M!sj&pO1S6q!sj@22O1S6r!sj&s!sj+4Z!sj&!t2$u!sj=5!-m#%6v!sb&vO1S6w!tC@4^O1S6!-uY%6y!s_%5VO1S6z!s_=6`!sW&{!sW&OO1S6|!uUA}O1S6}!s_&~!s_&QO1S70!tqAUO1S7!uR&72!s_$p,1S!,Sx&!wY;^O1S73!s]&4!t>&MO1S75!#e+%!s\71Q4TO1S76O1S77!sd&8!vo&zO1S79O!zw-!s$'!~7PD!~7&B!~79@!~7aC!~7+A!st%!~7BE!~7bF!~7R!w@/CQ!}`$!}X7DQ!}B$!}/7DQ!|q$!|^7DQ!|H$!|57DQ!|#$!{w7DQ!{a$!{Y7DQ!{K$!{C7DQ!{,$!z}7DQ!zgBDQ!zQ$!zI4DQ!z'$!y{;!sk1E!vA=E!vA=E!vA=E!vA=E!vA=E!vA=E!vA=E!vACE!vA:E!vA=!}<PH!}<&F!}<9D!}<aG!}<+E!st%!}<BI!}<bJ!}<^G!y^=H!y^=H!y^=H!y^=H!y^=H!y^=H!y^=H!y^CH!y^:H!y^?!si1I!u|=I!u|=I!u|=I!u|=I!u|=I!u|=I!u|CI!u|:I!u|;!|ZPL!|Z&J!|Z9H!|ZaK!|Z+I!st%!|ZBM!|ZbN!|Z^K!yA=L!yA=L!yA=L!yA=L!yA=L!yA=L!yACL!yA:L!yA=!sg1M!u_=M!u_=M!u_=M!u_=M!u_=M!u_CM!u_:M!u_9!{xPP!{x&N!{x9L!{xaO!{x+M!st%!{xBQ!{xbR!{x^O!x|=P!x|=P!x|=P!x|=P!x|=P!x|CP!x|:P!x|;!se1Q!uB=Q!uB=Q!uB=Q!uB=Q!uBCQ!uB:Q!uB7!{>PT!{>&R!{>9P!{>aS!{>+Q!st%!{>BU!{>bV!{>^S!x_=T!x_=T!x_=T!x_=T!x_CT!x_:T!x_9!sc1U!t}=U!t}=U!t}=U!t}CU!t}:U!t}5!z\PX!z\&V!z\9T!z\aW!z\+U!st%!z\BY!z\bZ!z\^W!xB=X!xB=X!xB=X!xBCX!xB:X!xB7!sa1Y!t`=Y!t`=Y!t`CY!t`:Y!t`3!yzP\!yz&Z!yz9X!yza[!yz+Y!st%!yzB]!yzb^!yz^[!w}=\!w}=\!w}C\!w}:\!w}5!s_1]!tC=]!tCC]!tC:]!tC1!y@P`!y@&^!y@9\!y@a_!y@+]!st%!y@Ba!y@bb!y@^_!w`=`!w`C`!w`:`!w`3!s]1a!s~Ca!s~:a!s~/!x^Pd!x^&b!x^9`!x^ac!x^+a!st%!x^Be!x^bf!x^^c!wCCd!wC:d!wC1!s[1e!s[:e!s[,!wvPh!wv&f!wv9d!wvag!wv+e!st%!wvBi!wvbj!wv^g!vx:h!vx,g033NQ4r!uG$O2g0340S7:Q1U!s;,Q34!wV%4r!sH%TS7;!sE,O3Q!s5+fO2Q2@Q!sg/g!sg+g!$PO$!x:O!$2/%5!$2/32@Q1=f3Q1!/m01!'z+4!,SX-!/lc/!s$1S7<!#ru%=!s{7!sl+!/m?27>!s]&?n010!s#$20!-$]$!yz\!$3o'5lp+05!$3oB6!$3oa6!$3oP1!xJ,h!x~$51S7@g035RS7Ag036ZS7B!{e&kg037`S7C!x4$g038dS7D!u4$BQ1Dp,1S!s0%Q27!s9'!,Zw&!s4$+05iQ2RQ1DO!/i;'g039AS7E!s0$:HS7Fg03;KS7GO4S7HO3S7Ig03<OS7Jg03=WS7Kg03>_S7Lg03?gS7M!+<e6!s%U6_O1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7!t$$`O1S7aO1S7bO1S7cO1S7dO1S7eg03@oS7fQ4YO1O2S7!|l%S7hQ4z!tl$fO1Q7fQ1VO1O4S7iQ2BQ!wf$B7S7jQ2Tg03C?!sI'!sQ/k!sQ%Q7JQ!vG%!tB%lO1S7mQ4WQ4DQ7gO4S7n!s{+D1g03E9S7oQ7mQ56!|M-2Q76!|>,pO3S7qQ7oQ7eQ4Y!|u022!sN,rO3S7sO2S7t!t]-!t%$4DQ7LQ7eQ7fQ4Q!uu%uO4S7v!sP04`!sP056!sP%wO4S7x!sz1;!sP1=!sP%yO4S7z!sz1Y!sP1@!sP%{O4S7|!sz1B!sP1D!sP%}O4S7~!sP1F!sP1I!sP$80O4S81!sP'jQ6\g03F?S82Q!z}+!wZ$83O1S84O1S85!v1$rO1S86O4S87Q2RQ7AO1O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8Ag03G1!}|'!}^$30Q4Zp!'bw$hQ5iQ6>!$-E'8B!$YI&ZO2S8C!$YZ+6tO!$YZ08DQ6>!$/j'8E!$[F&M!$Zq-6p!s\3F!$Pg0!$Py$!$PmF>!$1j'8G!t:'Q!t:0l!t:3H!$QK@f7!$Zm$8IQ65f:!s3&JQ60f=!s3&KQ5zfA!s3&LQ5qp-0Q1D!$Qm2g019JS8MQ1Df!xc$NQ!$[8+:dS8O!$Q|6g01O?S8!$R@9!$RW?Wg01@JS8Qg01?DS8RQ1DQ13O2S8S!$Rd%S8!t/$cS8U!sp7f3O6S8VO7S8WQ2`Q6SO1Q8TO8!$SD:i2L4__x1pB012Li2M4__p!s4%MS8X!v7&1!$lL%f0O2S8Y!v+%Z!s:&!s3$[!#:>,L!s+$MS8\f0Q3!00N$+04WO!$Yh$=i2N!$Xr&!$Zp$N!$Se,H!$T1,!$TavNi2O!tL'!t^%Oi2P!s8'!$\b$P!s+$K!|W&8BQ8DQ8EQ!{L\8GQ!ztCQ!zm$Q!zf$Q!z_$Q!zX$!$YAaW!$YA+3!x&$]!$YDB!$h~%0O2!$YL/!wi~!wi5!s+$O!s+$!wQ>m!,rR%4MO1S8^O2!$iu+!s4$!$n-%vQ2j!s7$S8_!#3Q0!$iz/8^!$iz2!$iw/!sb0!sC$!xxup-0!s%%!}%$!#4=68lS8`!xG$!xt%f1Q!s6%!s+&MQ1Df2O2S8af2!sK'O4S8b!s5/O4!yT+!#4q;U>S8c!yp8!#509!#4>94O6S8d!zd@g01E0S8e!u8$SQ8]O3S8fQ8Q!zw&4zO2S8g!zw&O7!tPR5O6S8h!|6A!t=$g01T4S8i!v~$!tH$2jO2S8jQ10Q3T!#==$k!tU+O7!#6_+O!vHO!}hA!$lc'2!s%O1!s%Q!$~Y$!s$_S8lO2S8m!vV%>aS8n!vg$!#:Q$sO2S8o!#4#&YO2S8pO3!#:a'q!wr;6O6S8r!vx-!w|EQ!ww%!wl%4MO1!t6+O8!#;=<!#;5&Q4__x!#MT$Q!#;;$i2R4__p!s:%Ri2S4__p3!s4$S!}W2g01UbS8sQ1Tf!-J/%f0!#6f%t!zu$O2Q1Tf3Q1UQ8tQ3VO!#dr+UQ8lQ21f2!v>$O2S8uf5O!sm'2!sm$Q!#4`2!#<M,Q!#<S$!s+$R!s+$Sf0Q3WQ1UQ3!#[J$2Q2|!$N@$!#<p%0p+048O!$o/$!#7~$!#7`}i2T!#<E&!$pa$Ti2U!s8'!$rM$U!s+$!#<W~!#<WL!#6o4Q!#Cw+!~&X8S!z^$!#5/&!#4|%!{t$vO3S8w!{w+x!soBwQ6XQ8f!#5Y+!{=@Q!#C8&f0!zQ%!tB%yO2S8zQ34Q8yQ8t!#V=$112Lf0!#ai$!sj$!#>,~!#>,KO:Q1pQ6M!0&#$8{Q8{!#bw&?Q8{O1S8|g03HFS8}!#Lt%lQ1SQ29g03IFS8~Q!#W{$nQ!#WvRj!#Wv2Q7EO3Q7FQ7GO4S90Q7hO2!~<%!/PR'O4g03JJS91Q8{f0O2S92!#`e%Dg03JlS93f0O1Q8~Q90!#T|'2O3O2i2V2bs!x$$VO2eQ!#Z<+Q7HQ7iO4eS94Q7@Q7AQ7IQ7kQ8@Q5e!t+%Q8~!sM$!sx'S95Q95O3!sn4k!sn$6!sn-nQ8?g03KiS97!sQ+!'o>&!#P[$2Ug01YgS98!zy$Z!yp$!tE$4Zf0O3i2W1z!u1$W!}z~!}zk!|rBg01TWS99Q!}O+!|uF!wJ%yQ8yO3!|\~!|\`S9:Q5WQ4Z!-;-&eQ4nQ2:!%#_$9;O2S9<O2S9=O2g03M7S9>Q4ZQ9=Q5_Q1TQ8CQ34!s8%O2S9?!#:a$!s<+!s|/4nO2S9@O2S9AO2S9B!sy%ZS9CQ8CQ9?!s+$Bg03NCS9DQ8!s=$5dp-0Q8CO2O3Q5b!vx$DQ34Q1Df!#H\$6!s4%!|^%NiS9EQ34f1f0O2O1i2X1y!sM$X!sS%S9F!{&%!%%?%4ZO2S9GQ9=Q9Ag03OGS9H!t4&!s%/2v!t@/!s19!sJ$Q1D!t%%g03OmS9I!tj+PPS9JQ2v!tj&4O2i2Y1m!sc$Yi2Z1n!s1$ZQ2jQ2j!tn&2jO2Q9<Q9@Q!tf81e!tfE!sJ$!tf+Q!ta'Q9JQ1e!t\,!tW%!tR&!ww$!vB'!x$$KQ9;Q4ng03Q4S9L!#iC%!v<&:Q2:!tL;~!uA':f0O1!t6&6S9MQ4DQ4nQ9KO<OBOBS9NO<O6!#35}!#P#$!zB%O!#Oz+9@!#Oz'9A!#B5&S9P!s/'Q!#Ou/9@!%:q39R!#Ox/!sk,!#Ox$S9S!#4X29PQ6HQ6:Q8JQ65Q8KQ60f@!#\f$9TQ5zfD!s3&U!#?hE!#K'O8T!#GbR2wO1O3S9V!#?|&9WO7S9X!#LT+!#]iW!t5$!#@x'9Y!#@xG!te+<O3S9Z!#N2+8!#A0G8Y!#H@%2yO2S9[O2S9\!#]['Q29f1!#AJ$9]O2S9^Q34Q9]!#4v%5RO2S9_!#AU%!#HC'!#7}$p+0!#3R$`!tE$=!#6e,J!#77,!#7I$!%3>|!#834T!s+$!#Gv%O4O3O6O8Q1pQ!#As-8|Q!#Af2!#?x&mO2S9aQ4WO2O1Q4DO4Q!#@Q+Q!#@L0g!#@G$!w9$!#@A6nO4eS9b!#?Q,tQ8>!#>_~!#>_+!#Y4;!#Xq&af1!#Xg,9c!|nDc!#IoU!#Ii$!#Rp$SQ8pO3S9d!s-&e!{x$!#S-$!/u`%2S9!#IR&!t#G9fQ8]O3Q8QQ9d!#J2+!#W4u8m!t30Q8d!t6/!v8e!#Y]%6O2S9gO3S9h!s9&7pO2O3S9i!#MX+9fQ8v!#U3'!vFJ!st&rO2S9j!vQ%!sB&!t8'5!tK$kO3S9l!#3n,!#3pB!s+$!#V1%!z2,8s!#Tn$Q21f0!#XG$9m!s-&nf!-y,'f1!#U|$9oQ9m!#Uh31!#Uh%f3O2!sx02!vH&p!v=$Q29f3!#4u%q!t$+3!uc$Q29Q9p!uR$!#4v/!#VA7f0Q3Wp!$}D,1Mp+046O!#Td$!#U~~B!#f`,!u`+!#L@%mO2S9r!ua'!s<'eO2S9s!um$!uj'Q9s!uk,r!uk+!#4E3tO4eS9t!#4E,vQ8=Q!#Lk,!&IW&Q4}p+01eQ!#Lf%}!xM$!#Lf$}f0O!#[U$!#La~!#La~!#La+!#W@1Q!}&%uQ99Q9u!#LrQ!#Vg$QO2S9vQ9v!#L|~!#L|`Q5WQ4}Q9=O2Q9>!s1%!#LV%6BQ34!sC'S9w!}O%!s<,AO2S9xO2Q9CQ6BQ9w!s+$xQ9DQ6BQ6B!#L6%6B!#L6A9F!y{%!#HH&}O2!#Ka$Q!#GC~!yo$9OQ9QQ9RQ!#F+HQ9TQ5zQ!#Ev]!#Dog!zL-!sS?9uQ6XQ!#D^Q!#DH4!{'$y!#JL$9yQ!#D:4Q!#D,~!#D,~!#D,49a!#6/$!#CzBu!#CzAvO4eS9z!#6[,xQ8<!#6[/!&OT%Q59p+01a!#6[%59!#3J+59!#6[~!#6[~!#6[=!#?B${Q99Q9{!#6SV!#@0$|Q9|!#6S~!#6Sd59!#6S'!s1$!#6S%!$1K%9O2S9}Q34!sN'S9~!#6^$!s<,AO2S:0!#6^$9}Q9~Q9}Q:0Q9D!s5$}!#6^%9}!#6^D!y~$!#6^%59!#6^~!#6^~!#6^~!#6^/{!#6^H{!#6^f!{6$:!%vb%:1!#6^~!#6^~!#6^K4`!#6^Ew!#6^AxO4eS:2!#6^,zQ8;!#6^/!&V2%Q5>p+01]!#6^&>!#6^,>!#F;~!#F;~!#F;C5=O2O3S:3Q99Q:3!#6fW=O2S:4Q:4!#6f~!#6fe>!#6f+>!#6f3>O2S:5Q34!sN'S:!/X+%!s<,AO2S:7!#6f$:5Q:6!s+$7Q9D!s/$5!#6f%:5!#6fE!tS$!#6f%>!#6f~!#6f~!#6f~!#6f-:!#WeH:3!#6fg!xk$8!#6f%8!#FF~!#FF~!#FFL;!#6fEy!#6fAzO4eS:9!#6f,|Q8:!#6f/!&]N%Q5Ap+01Y!#6f&A!#3U+5A!#6f~!#6f~!#6fD@!#6f$:Q99Q::!#6fW@O2S:;Q:;!#6f~!#6feA!#6f+A!#6f3AO2S:<Q34!sN'S:=!#6f%!s<+!sJ$>!#6f%<Q:=!s+$>Q9D!s/$<!#6f&<!#6fEA!s%$!#6f$A!#6f~!#6f~!#6f~!#6f/:!#6fH:!#6fg!{6$?!#6f%?!#FN~!#FN~!#FNLY!#6fE{!#6fA|O4eS:@!#6f,~Q89!#6f/!&eH%Q5Ep+01U!#6f&E!#3U+5E!#6f~!#6f~!#6fDD!#6f$AQ99Q:A!#6fWDO2S:BQ:B!#6f~!#6feE!#6f+E!#6f3EO2S:CQ34!sN'S:D!#6f%!s<+AO2S:E!#6f%CQ:D!s+$EQ9!s/%!$2~&:C!#6fEE!s%$!#6f$E!#6f~!#6f~!#6f~!#6f/A!#6fHA!#6fg!{6$F!#6f%F!#FN~!#FN~!#FNLB!#6fE}!#6fA~O4eS:G!#6f+81Q88!#6f/!&mx%Q5Jp+01Q!#6f&J!#3U+5J!#6f~!#6f~!#6fDI!#6f$HQ99Q:H!#6fWIO2S:IQ:I!#6f~!#6feJ!#6f+J!#6f3JO2S:JQ34!sN'S:K!#6f%!s<+AO2S:L!#6f%JQ:K!s+$LQ9D!s/$J!#6f&J!#6fEJ!s%$!#6f$J!#6f~!#6f~!#6f~!#6f/H!#6fHH!#6fg!{6$M!#6f%M!#6f~!#6f~!#6fLF!#6fD80!#6f@81O4eS:N!#6f,!$}4'f0Q1U!$->%86O2S:O!s4'5O2S:P!su67O4eg03QYS:Q!sw%O2S:RO6!s$7g03R:S:S!sh/!%#?%iQ8AO3O4S:TeQ:Tg03SAS:U!sB$!t@'lQ90O3S:V!s[&87!s/'!%$-'!%$a'!%%<'!%%o'!%&J'!%&}'!%'X'!%+n%Q!%,I+i!v2'!1sx0!1s~%:WO3S:Xf0O4Q!uD+lQ90Q:XO4S:YeQ:Yg012=S:Z!wl$!%:R&oQ6hO2S:[!&#=7oQ6kO2S:\Q6mO3S:]!sG6oO2S:^Q6qO3S:_!sG6sO2S:`Q6uO3S:a!sG6vO2S:bQ6wO3S:c!sG6yO2S:dQ6zO3S:e!sG6{O2S:fQ6|O3S:g!sG6~O2S:hQ7!wu$i!sG572O2S:j!%Bb,S:k!sM64O2S:lQ75O3S:m!sG68O2S:nQ79O3S:o!sG5!&/b%PQ1QO3O2S:pQ1S!z:$!tC%qQ5tO2S:rO2S:!vX$!s5$uO2S:!vF$wO2S:xO2S:!v4$zO2S:{O2f[Q:ZQ:]Q:{fW!s1$_Q:zfS!s1$aQ:yfO!s1$cQ:xfK!s1$eQ:wfG!s1$gQ:vfC!s1$iQ:uf?!s1$kQ:tf;!s1$mQ:sf7!s1$oQ:rf6!s1$qQ5tp!%DA$QO4!s$9!uy,:[Q1SQ!$aW'o!$aWSkQ!$aW?:|Q7mO2!%Gg0:\!tC&:|Q7K!%56,JO1O2S:}!%8,$:~!s_4^!s_95L!s_$;0!s_%;1!s_4`!s_-h!sD4b!sD-!t[+u!sz%2!sT4d!sT65U!sT%3!sT4f!sT7B!sT%4!sT4h!sT,:}!sD4j!sr-e!sD4l!sD,;0!sD4n!sb-f!&7o$;5!sL4p!sL,8!sD'5tO2!s$9S;6eQ;6eg03TOQ:|!yY%2BQ6c!$[E$UWS;7O2S;8Q!&Z%$;7Q2jQ7mO4Q2BQ!s=/6jQ:~!s=6nQ;1!s=6rQ7h!s=551Q;2!sT6xQ;3!s=6`Q;4!s=6}Q:}!s=571Q7e!s=63Q;0!s=67Q;5!s=51PQ8!s=$RQ;8!#9/8O3O3S;9O3S;:eS;;Q;:Q:ZQ1TQ2|Q34p!-?`8!s%~!s%I5[!${mD!s$aS;<O1S;=O2S;>!$JD%!#Cq'!y|$?Q34Q27Q!sJ%@O2S;A!sM&3Q!vZ$!#4m%1N!-T2$;BO2S;CO2S;D!sv/p+05lO2S;E!%O6%l!&AQ%!2C~%;FO2S;GO2S;H!#8k$;IO2S;JO2Q:ZQ2|Q;>!#Pi~!#PiK8XQ!%9-1Z!%9-&!#ER,!#O/~!#O/A!vB~!vBJ!%@<8!$bJ]VQ9WO7S;K!%'>IS!%9L+!zw%L!#L`&!$S|F!$Sv'Tf1Q9[O2S;MQ34f1!ss$!$RD3Mf0Q2|!x{~!x{]O4Q:ZQ;AQ;J!s/$?Q;@!y7~!y7~!y7A!x|ApQ8QQ!%Ew'Q8VO7S;N!yaI!$:]%h!yVYQ1UQ3Yf0O!/i8$;O!#6Z&1f1!$Yb$;P!yh;z!$X|&4^!#3f~!#3f~!#3f~!#3fq!#3VB8QQ!$nw'O7S;Q!yUI9hQ6XQ!#4,]!%02$!0Xj$;RQ34Q;P!#45<!z,$!yN$O2S;S!yX~!yX^!#4C%DQ;IQ:ZQ3QQ;C!#=p~!#=pTR!'=8'+04?!}4~!}4~!}4~!}4~!}4=!$l8%D!'&M'!%BcK!#>K-B!se,!}AZDO2O2!#>L%B!}=:3Q!yW~!yWa!}3&HQ5t!s/$EQ;G!}3~!}3U1Up+06CQ1YO2!s0$p+06=!}:~!}:~!}:~!}:~!}:C1Y!}:aF!}:c!2m9$!}:&F!#;Q<1V!yW$!y^~!y^`O4!#b-,!#S1-g03V_S;T!#ax$60!#axSl!#ax@;UQ7dO2S;V!#qy$;VQ;=O2!#UV1;TQ;UQ7lO2S;W!sO&W!sO=83O2S;X!sO&X!#6i$!sO84O2S;Y!sO&Y!x~%2!#^Q,S;ZeQ;Zeg03WcQ;U!#^<&~Q1DO2S;[Q6f!%8E%7dQ;=O4S;\Q2BQ!s@0l!s@&]!s@383Q;BO4S;^!s@44Q;FO4S;_Q2RQ;[O1S;`!#\-+aO2S;beS;cQ;bQ1QQ5teQ5teg03Xl!wr&1!wrTm!wr@Q;`O2S;deS;eQ;dQ:Zg03Z5S;f!#od$60!tG&2!tGTn!y;BgQ6fg03[=S;hQ2@Q7oQ!%xl$!&u$%!-~h$;iO3S;jQ2TO4S;kO4S;lQ1TQ!to-!sp$Q!sk&q!sP&mO4S;n!sP?s!sP&oO4S;p!sPA6\O4S;qO4S;r!#\'%sO2S;t!#\'$!#zZ&Q6!%XD$S;u!$}r'6tQ;iO2Q9_O2!#8$~!#8$Q!#8'6!%dw,!%e5&2Q8bO4!%38-!#8OCO!#SHT!%;k%!$/?$!%2w$OO2S;vQ8vO3S;!%KU'!%2@A!t3G!%>/,1!//t&O3S;x!t24TO8O8!%3[v!tX%;v!t@&S;y!%3^0!vJMSQ8gO3S;z!#;7'!%1mX9^!%yf'f2O2S;{!%0@-!|&${f3O2S;|!$'/+!%UZ%!%0kE2p,1SQ6tfEp+04\!%0f/!#;k~!#;kEg03\CS;}!%~i';~!16Q&DQ4wQ1VO3S<0O1S<1!s<'ZQ29Q1eQ4wQ6tO2!%Pi%!sd$<2O!&3q'S<3g03\dS<4!sF,5Q5p!#:P+<!#?N$Q<2!sE$!vj'S<6g03]KS<7!s`,8Q34!t`&2S<9Q1T!s7&<!%2g%<2!sB$!sk,:g03^2S<;!sk,<Q<!2bo&6t!uS$!sS'=g03^XS<!&%k+<?!sS,<2Q!#bX$!sS%@!sd$!s=$1DQ;}p!'ep'<A!v]-n!v]&BO!vZ&!#9/$9!%S1&t!s^-CO2Q5X!v\/DQ<4!sG-EQ!%L&$!s4%FQ1TQ5kQ34Q5X!s:$!un,GQ<7!s_-H!vF$!tZ$2!vT'n!t:$Q1UQ!'mi$!sd-IQ<;!sd-JQ<B!u{'C!vP0KQ<>!sO-L!sO,5Xp,1S!sP,M!sa$D!t:$Df5Q5dQ6DQ!'__$!u1%Q<FeO1S<NQ!%I4$34f0!sA&S<Of=!sY1!yA$Q5peS<PO1S<Q!yh+f!$d\$f8!x1&RO2S<S!#9n%!#9b/!#9\E!%PV$5!sj$T!%PV+5R!%PV+!%ke'S<U!s/'V!%PV/5R!%PV3<W!%PV0!%yP1S<X!#:y-!%x`/!#?h$6Lg01PgS<Yg01QSS<Z!%nK$R<S<[!z8$?O2S<\Q!s?&3_>S<]!s1&!187$3`H!%EQ&<^Q!s\%2kO2S<_O3!s^%!s<'!'ox&S<`g01V<S<a!t=%VeQ!%V5&<b!sT'fO2S<cO3S<d!#A,$g01ReS<eO2!#<`&O3!#<b7!#<n63!%zq%3O2S<fO4f3!#<x+f3!%II+!s=-S<g!#=HQ!#:a[!#=B$4GO2S<!#i8&Q8h!%HYE!s=8g03`fS<i!t]U;xQ99Q6W!#;M&6S<j!#<=H;wQ99!#<=$g01SQS<k!sw&8SO3S<lQ<h!%vO,!#>MY8r!#QvA!y`$;v!%LE+V!#R`R!$J40;iO2!sp&Z!#>Z,!#>\Hi2[4__x!$MF$[!#>j%B012R!}B3;|Q<0g01jES<m!~^'n!#5\%9q!#;n'f2O2f4!#8'+Q1Tf6Q!%I#&30!1Dd'!s:+!#GZ'!~x+!#?J<[!#?P$!s+$Rf0!$&S$fGQ4wO2fGp,1SfHf>fMp+04cO!'jX$=i2\6__sat!'hL$\i2]7!s6$!'iw%]i2^!s7&!$Lu$^i2_!s7&!&6s$_i2`!s7&!#UL$`i2a!s7&!&5]$ai2b!s7&!#A%$bi2c!s7&!%xN$ci2d!s7&!%z3$di2e!s7&!tw%ei2f!s7&!tx%fi2g!s7%2!tx%g!s+$Ki2h2H!s8%hi2i2H!tA%ii2j2r!s>%ji2k2q!s2%ki2l2H!t2%li2m2H!tO%mi2n2H!tl%n!sh'o2H!uH%o!s+$3i2p1q!s1$pi2q2H!uv%qi2r2H!v;%ri2s2H!vX%s!tc't1!#B~$t!#W6%!#MM&8~Q;gQ7hO2S<o!%~v'UQ29Q<o!xy,O2eg03aJS<pQ;gQ;jO2eQ2@p-0g03bOS<q!#Np%;kO3g03blS<r!#O9,g03d0S<s!sL-S<tO4Q!sv%<tO2!&RD,101eQ;leQ:ZQ;nQ;t!#OP+57!tn+27!%N_$!#OE~!#OEU!#`GT!#zOQl!#_IV!#z>+9Q;P!%Q_%!~34!#z<1`!#er~!#er~!#erE<TQ<VQ<WQ!#A%0!x]66HQ<U!$U/:!xc]!#y]Ji!#9A1!xcOR!|9&;P!|9,!xc8!#yG,c!xc0!$TO~!$TOY!#4n6mO2S<u!{=&!#4n&u!uk,O2e!#3q%7q!#4i'Q!#4d+mO3Q!#4_/Q!#4Z+mO3S<v!#4Z+v!#4Z5n!#4Z$pQ;sQ:ZQ8C!tR%p,1S!%[f$9_O2S<w!#mw~!#mw~!#mw$!&NU+9Y!zGIS<x!t=&8ZQ9^!z:5S<y!$;w/\!#3y~!#3yRS<z!#3|~!#3|~!#3|:K!#FRQ!%i0&!#4/'S<{!#42PM!#E/%1!{o/|!#9q8!$;q'_O3S<}!s{$!#46~!#46seO2S<~!%j8$=0!#49+~!us,O2S=1!#4<'s!#4<6o!#4<=oO3S=2!#4<'=2!#4<5p!#4<$r!#~H%!&/V$<!%b1%1UQ4Y!%nU$=3Q!+5o%3dMS=4!t@+1SQ4ZO1S=5Q4@O4Q6\O3S=6!#BFs!{uj!{rY!$j|D9YQ<{!$j$N9^Q<|!#<Q0!%}R+_O!#Hn$!{7~!{7_Q:ZQ=3Q=6!$+b~!$+bK!x=3!&\%O8vQ8QQ9j!#Xf&!x+:Q=3!&[n~!&[nRg03eM!}9+4ZQ4@Q!#9w~!#9w~!#9wjw!$,o&gO2S=7O3S=8!#G6US=9!#:,1Q9]!s{$!#G99S=:Q!#9v~!#9vdQ5_g03f\S=;!&w;'4@!#9h$!+A~'!vT$<!+Av+=;Q2:Q1Ug03g6!s]+!+Ax,4@Q1g!$|I%!sd%=!+A{'!~o~!~o~!~o$6YQ8QQ=7!~oD<!~o~!~oTS=>O4Q1=!#=L&Zg01aTS=?Q1<f0O2S=!&>U%=@Q29Q4ZQ2:Q4@O1S=AO2S=BO2O2p!+%B$g03gX!so+Q!sj%1O2S=CO2S=D!sm$CQ=BO2S=E!#>h$!s<+!t'%1gO!$1;$=FQ9CQ=DQ=E!sJ4!&B4,gO1S=GO2S=HO2Q9EQ=DO1!%'`@=CQ=C!z=&=CO2Q=BQ=H!&E-829!&E-D!sJ$Q1!&E-629!&E-:!s%$9GQ=AQ=GQ!&DvM9M!|N&==O<OBO<O6f0O4Q=F!|P~!|PM1!$,Q7!&9<E!#ncU8wQ8QQ!&8hI9fQ6XQ=8!#k>4!tIXS!tIT!&]4,!#kmH!x~'!|]$8yf1!$?Z&29Q8y!#68%IO!&5t'f1f!$?}%2Q9o!#_a7Qf0!}L&IO2p,1SfG!#Ri~!#RiRi2u3Hx!#5s$uO2i2v2Hx!v'$v!{d%O8!$@:&=1!s+$!#Jz%Q!#Ju0=0O1g01ZaQ21Q7r!%O7%!#K%%!#ZF%!#Lh/7sO4!#M84q!#M8=qO3S=J!#M8+J!#M85re!$B?,g03h?!sr/!$?<$!su$O2S=KQ;kQ2BQ=KQ;m!s/'o!s/'qQ2RQ=K!$;s+S=LO4S=MeS=NQ=MQ7@Q6c!sw$7Q1DO2S=OQ1~O2S=PQ=PQ6cQ!s7$p-0f0!sM+p-0f1g03iHS=Q!'?e%6fQ1=Q1~Q!&F|'!$=w$8!$=wR64!$=w?f1O2!&WC$f!&U[%w1si2x1kn200112X00012112w12x!s:&2!s:'X12Z!y%$2S=RQ6f!uT%Q6f!uO%!$>h$O4!&b]+S=!u#$=P!sS7mQ4WO4Q4DO4S=T!sN=eQ4YO4Q4@O4S=U!sv?56!sv+V!tF@`!sN+W!sv@;!sN+X!sv@Y!sN+Y!sv@B!sN+Z!sN@F!sN+[!zA$PO1S=\O3S=]O3S=^O3S=_O3S=`O3S=aO3S=bO3S=cO3S=dg03jMS=e!yr&29!$22'wO2S=fQ4z!&?}$21Q4tQ21Q3!#DX'O2S=g!sO&hQ=fO2!s@,Q;u!#E/'2:!xT+1S=ig03kX!#=t&i!#qk~!#qkL!#E-f6Y!#E-B!#Hb-!vG'!#E@~!#E@R!$8V'wO2Q<!$8@5w!xT%!+}g&!xh$j!$#;,!$8=&wO2!$;l/=j!#Ex%j!$;l/!$84'!t>$!$;W,!sV$1UQ=j!$8%/!$7~'!sV$!$:x&=f!$7{,!$7x'!sI1j!$7u-!sX$D!t'$DQ;~Q<3Q<5Q<6Q<8Q<:Q<<Q<=Q<?Q!$;k3Q!{U&!v:+Q=g!v9-h!$?0$!{z+k!v80!sc+!v70k!v7&k!v73!t:,!v6/k!v6&k!v63!sU,!uj+h!v51!sH6kQ=g!v3,h!s:&1DQ<AQ<DQ<EQ<GQ<HQ<IQ<JQ<KQ<LQ!$;Q0Q<NQ<OQ<QQ<SfEQ<!3k%%!$:h$!#K]$f@!uQ&fM!sF2H!sF%H!sF&!$;&Y!$9_=!#JL5!$9q$3m!$8p']!s+$!$97&6_O2!$9414AO2S=l!s:1@O2S=m!sd-!$U\'Q<Y!sQ'd!sZ07NO2!s7&=m!tL4\!tD,_Q<a!s/$b!s}-!t%%e!vF$!u;$!t6-!ta%D!t,+!s7&C!s73BO2S=n!tI3=mO3Q!$;1&!t3&!$;-+!$;0?!$;&&9!s624!$;:%8O2O4O4f2!s\;!sL$6O2O4f9!'7C-f!t<B!s^$5!s^&!sD99!tJ&3!sj@7!tJ5O!$S#Z!$;=V!&Qm%nO2S=o!$;H1!#^`I!$St$]O2S=p!$;P'Q!$;K$=o!sF'1Q2L!&}E$!s8'^O2S=q!$;`e!'4v8;O6!u/G2MO2S=rQ6XQ!$To'!$?dZQ!$>qJ!&`K%!vG$=p!$=I$6YO3!v]3;x!v],!#A#&sO3Q=r!vUe!$1YE!tJ%76O2S=t!#Q~G=t!vg~!vg7!va+v!v\89fO3Q=t!vL~!vL34UO2S=!&Sr'!z[:<O6!v:~!v:%!}D0lQ=u!u|N!t#Aq!#3//!#Xt_;zQ!&hl/gO3S=v!z&H!xj&v!|H%!sl+;z!#k{&!|s$=sQ8S!|m&!uw,!$FI%!s$,!$^1K[i2y4__x4!s4$yi2z4__x5!s4$zi2{4__x6!s4${i2|4__x7!s4$|i2}4__x8!s4$}i2~4__x9!s4$~!s+$!$GG9!s%5<BQ!$GQ&!#B#$f4!#D3&nf9O2f5!$GM0:Q<RO2Q!$G|'21Q29f6!$G[$!#MG+!$H8'5O2f:!si0!#Af%9!#Af$9!#Af&!sx,9f8Q4Y!sk/6O2f;!sk7:O2f?!sc-f:!s[,7O2f<!s[/!sG$;Q1!4#^%!$'H$8!$j@$=wQ29f9!s3&x!$$s'=x!uK1!sN$Q21f:f8!ug/!s$%!#^?'!s+M!$JY6y!s+$z!s+${!s+$|!s+$}!s+$~!#r+$!s+$Rf0Q34fU!#G2$!v2%GO2fAfGfNfUf@!$K4%OfVfFf>fMf=fTf<f[p+021O!#NB$!#Nl$!,8'$gi30!$ID%1pB2130i31!s7&2!s7$1i32!s7&3!s7$2i33!s7&4!s7$3i34!s7&5!s7$4i35!s7&6!s7$5i36!s7&7!s7$6i37!s7&8!s7$!$Is$K!s+$!,96$ii383H!$L|$38i393H!$L4$39i3:2r!tl%:i3;2q!s2%;i3<3H!$K~$3<i3=3H!$LD$3=i3>3H!$Lb$3>!sk'?3H!$M?$3?i3@2r!uw%@i3A2q!s2%Ai3B3H!$Mu$3Bi3C3H!$N;$3Ci3D3H!$NY$3D!tr'E2H9!s2$!#R?$j!s+$k!s+$l!s+$m!s+$!$LF%!s+$!$L@%!s+$!,<L$!$LG$!,8}$!$L%%!s+$tO:Q!#_,C3!$u~So!#_,?S=y!'Af8O2S=zeQ!s&'7@Q=PQ=RQ=TQ=cQ!#Z1'3\Q3Y!'?{%9;g03m_S={!#o1&;O2S=|!#wA~!#wA~!#wA3o!#Y9M4n!#Y4~!#Y4TS=}!#r?~!#r?N!$&o>!#>dU9dQ!'#\44WO2O3S=~!#>lN~Q=o!$>H%e!#E{+!$5mC!#9r$9m!#9@%0!%LH$>0!tS$S>!2z'+>!y,%Q9!$me&!$69%2sp!'OC~!'OCU!#46==y!$KP$>2!'4;-O2S>3eQ!s&'!#35+UQ=b!#35'p,!'u_&Q4@Q=Ag03o!&gk&=AO2Q=>!zc~!zc~Q6TQ!'U{B!$23$!#wm'S>4!ysJ8zQ1UQ=IQ8tO2S>5!yQ/!'Um~!'UmW!yPBeO2!&F^'@!yM%6eQ!s&'!yM,VQ=a!#9\2!'+l$9;Q={Q=|Q!#5#~!#5#~!#5#I!$^A'!#4iF9l!#4id>!&u`%>!$b\+>7!#4_~!#4_~!#4_&>2!&|m-O2S>8eQ!s&'!z,,WQ=`!z,48!z,~!z,~!z,Y!#<-2`O2O3S>9!zCN>9!zCh4`O2S>:!zC,:!zC~!zC~!zC0!&tR,O2S>;eQ!s&'!zC,XQ=_!zC4<!zC~!zC~!zCh5;!zC%<!zCO<!#5`h;O2S>=!zC,=!#5`~!#5`~!#5`-;!zC0>eQ!s&'!zC,YQ=^!zC4?!zC~!zC~!zCb8vO3S>?!z;O?!#5XhYO2S>@!z;,@!#5X~!#5X~!#5X-Y!z;0AeQ!s&'!z;,ZQ=]!z;4C!#5X~!#5X~!#5XfB!#5X$B!zCOB!#5XhBO2S>C!zC,C!#5X~!#5X~!#5X-B!zC0DeQ!s&'!zC,[Q=\!zC4G!zC~!zC~!zCiF!zC%E!zCOE!zCiFO2S>F!zC,F!zC~!zC~!zC1F!zC0GeQ!s&':Q!zC%O2!&Q;640SS>H!s}&=y!$An%=SQ=dO3S>IO3S>JeS>KQ>JQ5dQ6M!$Af$>LQ>IO2S>MQ1KQ>Lg041YS>NQ1[g042`S>O!+YM/2eQ84O1S>P!&;-'>QQ6\Q2BQ2@Q2T!s/&6\Q2RQ2@!#h%$S>RQ2BQ1?Q;7O1Q91Q;7!+%,+!sA6g!s<8u!s<8w!s<8y!s<8{!s<8}!s<780!$2l$!s<&!&A44S>Sg0443S>TQ1xQ;9Q;aQ3?Q!$KOO0!#kH2O2Q=LO5S>UO7Q!w~%VdQ>Vg045?S>Wp,2fxQ1[Q>OQ>QQ>RQ>S!tJ&=Lp+065!tLN1!tL3S>XQ7E!#lo$Q1x!+fb$63Q1zg046JS>YQ7fQ7<O1S>ZQ2B!v]$M!$Fk%!s4%u!s/'m!sF,4?!sF,MQ4@!s4,}!s=-B!s=,w!s=-D!s=+;!&Ew$7Q85!s/'6!sO,7P!t3/7Q!s40R!s40S!s40T!s4+80!s/&:~!tA'!sO+h!sX-Y!ta,3!sX'!u@';2!s/'!ss'7e!s8'!u,'7y!ss-a!t[,{!s=-cO!wd$!z:$3!s$aS>[Q2Bg047SS>\g048Y!+`q%4@!&IW'>\O1O3S>]Q>P!tU$[Q!%mQ'!%m@'!%m/';_!s/&!%m8'2f!&I^%;<!~u%^!&Jn%!sJ/!$M-%!sB8k!s=84?!s=9@!s=9A!s=9B!s=9C!s=9D!s=86_!s=87N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9!wd:`!s=9a!s=9b!s=9c!s=%;`!|zE!s$IS>!|N%hQ;j!s/&7q!s/'s!s/-RQ;h!}N%!tJ&S>aQ!$`,';hO2S>bQ!%rN$!sk%7sO!~-%b!s^%cQ>`!sX&=PQ;7O2S>dQ6f!s4%Q=[Q8!&Ug%!s=0ZQ7}!s=6YQ7{!s=6XQ7y!s=6WQ7w!s=6VQ7u!s=6TQ7g!s=6S!#>h'!uN%d!#<y6eO9S>fQ:X!#A9%5dQ6cg049_S>gQ6M!&io$2S>hQ6fQ!s9,Q!s[$O4S>iO2Q1KQ>hg04:hS>j!#<S+6\!#<V%!#>$4>X!#=G'kQ!&j~&8Q>iO3dQ6]g04;iS>lQ16f0O1Q16f!26m&KQ16f2O1f1f0!&o^'=?f3f2O2!s/%1!#H&$!$6q/Q=?f2f1!sI%!$c+$!sc%6f3O1!sA$!%f:&>nQ>m!sB&4O1!t$$!sB&g04<!3DK&3f0n20!$gG&12!s-%0i3F2b2pB013Fi3G2b1!s2$GpB012ZS>oQ!uM4>npB113F!s+$GpB1!sO$pf0Q1<Q1yQ1SQ1xO1S>q!$|P&x!w;%!uM$!sK%!uO$Q1<Q>qO2O3dO!%Tk$tS>r!5hI&f2Q98Q>LQ>I!s+$!#Fu&!$/+$6!$g3S2Q!$/+?>sf0O3i3H1l!ux$HS>tf1Q>N!y77kO7f0O6O!3o1-Tg04<kS>uQ>sg04>0S>vQ>fO1S>w!xj%TQ2?Q!$mD$!5i_$4?4S>xg04@<Q;9g04ADO2S>yQ>!$;G$2TO3S>z!vZ$=Q1L!y%%S>{!+~v%!3[w%S>!%>f-3!tY%BGS>!&w0%64Q>sQ>fO4!,'m96!3_-%6!3_-$S>~!,'p'0!&eR%!uJ$CKS?0!uJ%?1O2O1g04DMS?2Q>s!se$g04ETS?3!sJ&4O!/U,$O4!$;S&!,$Q$!vT/Q>u!xA&7!xAT3!xAA?5Q!wA0!vh+!v_+!-0>%S?6!v_2Q!vZ+5Q?5!vZ@!-3H%6!-3H$S?7!vZ4?5Q!vM%Q?2Q?5!s|&!v;9!,0lN6!/Nu%6!/Nu$S?8!,0o,7=!,/$%S?9!,/'V6!/Nt'66!u$$!,/'B!/Nta6;!{B$?:!#4k&!wR%!$A~&S?;!vA&!,6,1!yZ19!yZT5!yZB<!yZ=?:O3S?=!yQ<7Q?<!yQ5!wl-!y7+<!y7/<!sb&!y73!u_0:!u_T6!u_B>Q>wf1!u_5!wg+<!|;'?!uh<8Q?>!|;@:!zp&8!zY&@!,=u-!v&%>!v&/>!s|&!v&1!|3P!/NJ%6!/NJ$S?AQ!{wZ!/N5'6:!z%$!{wC!/N5a6?!{w%B!{w;C!{w8!y8+<!y8T8!y8BDQ>wf3!y851Lf6f1O2Q?BO3S?E!y5<;!ti&=!tiT9!tiBF!|v6A!yr+4!yr'F!yr/F!ta%!yr4!uS47!+=m$!w[$!3et%S?G!u\<<!u\&>!u\T:!u\BH!|j@!3jI%6!3jI$S?I!uv+5!uv'H!uv/H!sS%!uv0!|hP!/O2%6!/O2$S?J!|h[!/Nu'6!~N$!/NuB6!/Nua6!/Nu=S?K!|e8!y%29!y%-B!y%'L!y%<?!y%&A!y%T=!y%BM!{_6J!xg+8!xg'M!xg/M!ta%!xg2!t}-@!t}&B!t}T>!t}BN!{$@!3nN%6!3nN$S?O!u?+9!u?'N!u?/N!sS%!u?-!z~P!/Nf%6!/Nf$S?P!z~[!/NQ'6B!xT$!z~C!/NQa6!/NQ=S?Q!#8e8!xJ'B!xJ&D!xJT@!xJBR!zI6P!x0+<!x0&!tL%E!tLTA!tLBS!y//S!xE%!y/0!xr9!3r$%6!3r$$S?T!u#+=Q1S!#iz$?Ug00LYS?V!sP%=5g04FWS?WQ4@!vr$!~^%!4FS$O4S?Y!%Fv+!v+/!t'2!v++F!v+TB!v+BZQ>Z!v++Z!u,%>]O3S?[!v/BG!v/&E!v/&\!u&+>Q?UQ!uz%EQ=5Q!uu+C!uu%!3O+$!2hy&ef0O1Q?YQ>oQ!#Us&7=Q?U!#Uk%7<!#Uk17=!#Uk'?U!#Uk/!#6u&M!sM$<Q1QQ1R!s2%O2dO3Q?UO3Q98Q1!t-$1=!uR;!/RI%6!/RI1@f0!uN&G!uN0E!#Yl$!uK$i3I1bpB013IS?^!#Mv%O6!t8;!-?l%6!-?l$S?_!t;+?!u|$!t<$F!t<0!'gt$?`!vd'!zS%!#47PH!u;$!t&$O<S?ag04GT!shC!yr%!//q7!vS$!t#2Q4Zf0Q9:OCS?b!toSI!uq&H!uq0F!w/%|!u4-2O<S?cp!zG%!3kGC6IO8S?dg04I5!ueT!42`+!4Rw+p+06JQ4Z!tr,HO2S?ef0!$'}~!$'}K<xQ!%x_056O!&,Z~!&,ZR98Q1~Q4@Q1~!$'=%4Z!+s='S?f!%b,%012ZS?g!%f:~!%f:\Q=9Q=:!%vm-59O!&'z~!&'zcQ1UQ=B!%y1$?heQ3?Q1@Q?eO2S?ig04JNS?j!{5/kO6!wq/g04K^S?l!4kfF!|5%O8S?m!xJ-!&B/$Zg04LgQ6!-zF&2uQ21!sa%O!'FG%6d!sE+p,!3^;&!s>1!3QM1!sC3i!sC?!39u/!sC3!3/3/!sC3!2},/!sC2!2zv,A!#nd$6!#nd1S?nO3Q4ZQ=Ag01f!&[\$3^Q?n!s;%!$8B~!$8Bjx!$6aD8!$z#$!'jc~!'jcZ1!6#\$4ZO2S?oeQ?oe!w;~!w;k>4!w;E>5!w;~!w;cQ=B!&7-&3^!#KN$peQ?peO7O5Q?lQ!#3,$=AO3eQ?iQ?kO!%|/~!%|/Kp!&mB;!%fox!&E2%!%eL'!&j4L!,DX19fO3S?q!$AN&!&j2W1TQ8[f!&=`$f1!%lY$!%-30!%,a0Mf0Q5^Q3BQ3Ap+022!#Ho%!$Ag~!$AgLES?r!6diB!#ET%JQ=5Q?eO3O8S?sg04N6S?t!#V7LO!#IT%!6E&$S?u!#V7ZN!#V7'Lp+06K!#V7BP!#V7a!6E#=S?v!#V72fDQ?t!v'D!4?@%6!4?@$S?w!#LY'E!#t3+!v<X!4?<'6K!w|$!v<C!4?<K!6gz,EO3!vI01LfG!#`j,!4?O=S?x!vO'!ym&K!#LC/!+$D$?yQ:Z!vY;!/uY%6!/uY$S?z!vY+DQ7=Q?y!vZ]L!sd$!v[$J!t\&S?{O<S?|!st$!#Mi@Q?yO8S?!4]>86!/v&'S?~Q28Q!6lc&!u}&Q!u}0OO2S@0O3!6l~6!wk;S@1!wn3DO3S@2!wq3F!wq-!/w$5S@3O2S@4O2S@5O2S@6O2S@7f4Q:ZQ?|Q@6g04NP!vwU?{Q?{!/Lq$1CQ?{O2O?!sz$}Q@5f0Q:ZQ@1Q@4!v[,!vH'g04O!'&c&Q!v2%Q4ZQ@0f!%Z~'gf5O1Q!&A%%:f!2zr$@8!#;o~!#;oGp!&nb3!%YZ,\!%Z<,cO!%Xv4S@9!%Xw76!&lu+!s6$<f!&lX-!%X8,<g!s?1!#=4B!#<;@!%R?$oQ9g!%Hj%!'WB'!%U;Yq!&m+H!sd9;yQ!,cY/!'&w$!%IlN!#=q%B!%Hp7UQ;Pf0!#lR$8uf!#l\%!%Ca$4O2f6O!%Co&3O!%EG8!%E%6!%D],2!,2|-fMfIp+04bp+05>!&h[&!#=M,!#>a~!#>a9i3J5cst!&gK$3!sG%K!|~1!|on!&>;l!%N$2!|SB2!|S,4!|S8!%b_,!se%MQ1D!xr$!sV-S@:!|od?qQ!'1w-!|d[!&s[A;v!}r$!,q#+!%Y4~Q1DQ2IO2S@;!#I4'!%Y487O6S@<!#IOJ!vI%!&tsU!~X-y!~^@!~a$29f0f1O2S@=!#Ii$Tf5Q1Uf3!,n2%!~q$Wf!%10'f3f4O!&tOQy!~w5!,@A$3\!&0{$!#<:$2:fOO1fPfKp+04ep+05AO!&rY$!#_@~!#_@[!#37'!v7%5Q2:f4!#=+$>!v?$e!#3Q{!#gEj>!#gE~!#gEP!vl+!#bX'!#g$'!#71~!#71_!#g25A!#g2~!#g2b!w&+!#g,+@0O2S@?Q!#g$'OO2S@@!#g$0!,H0'f6!#EQ'Q4Z!~r%?ff!&t}%012Z!{Y~!{Y8!#5+5!#EZ1!%yz'=m!#EZ0!sM2n!sM-`!#F%5!%wy4a!#</33Q!#;kk!#9E+!%ik^!#FP$@;!#FPU!,TRa@;!,W\$@A!s-$Q8QQ=s!$x6M=s!'22'@A!#=`~!,WQ%!t3+!#HB1!#>pr!u{,!#>J/!w5W!y?%!vM,vO3S@!%'WN@BQ=7!y-2!%m{-!#?Ut@=f3!#?1%1f4Q26!'|o$!,WS/5!,XE$@C!s-$!#K^$UQ29f4!%lj$@C!#@#'!,XG&6!,XG&7!#L3-6O2f9!t'-f5f6O2Q29f!3S7%@D!t&'Q@!&Yh$f5O!%j|F!#@tI3Wp,!-/k%Q2:fGO1fHfCfDp+024p+04]!#y5$!vu%!#9%$!#<U~!#<U-!v3%@>!#7n'=B!us%eQ@?Q@@O6O=i3K3Ha!$`U$Ki3L3Ha!$`V$Li3M2Hc!s2$Mi3N2v0!s2$Ni3O2w!s2%Oi3P2a!s2%PQ:ZQ@2Q@3!&ox%!#ZI'DQ2CO2S@EQ1SQ4}O1S@FO3S@G!sL3EO2S@HQ1SQ5EO1S@IO3S@J!sL3HO2S@K!sL$9O1S@LO3S@M!sL3KO2S@N!sL$JO1S@OO3S@P!sL26vO2S@Q!+O=$@R!sD3yO2S@S!+O:$@T!sD3{O2S@U!+O7$@V!sD3~O2S@W!+O4$@X!sD272O2S@Y!+O1-@!vR374O2S@[!+O-$@\!sD38O2S@]!+O'$@^!ut3NO2S@_!ut$>O1S@`O3S@a!sL3QO2S@b!sL$AO1S@cO3S@d!u=0hO2S@eQ6iO3S@fO2S@gO2S@!s=$iO2S@jO2S@kO2S@lO2S@mO2S@nO2S@oO2S@pO2S@qO2S@r!}l&!t&-!s\$s!+Te$@t!sD3!sf$u!+Tb$@v!sA0sO2S@w!+T\$@xO2S@y!'bJ$@GQ@rg04Q4S@zQ1=Q!z2%!$;t'M!$;tSI!$;t@@{g04QRS@|Q>[!{M$O2O1Q@Ff@Q2C!0<|%=Q@FO2S@}O6Q@G!$9d%@F!uF$KQ1=f0Q@F!$%w$3IQ@}Q1LfE!ss$f0O6i3Q1!~q$3Q!uY$JQ@qQ!uT&H!uT&@{Q!tP&E!tP'If@Q2E!tP,IO2S@~O6Q@J!tP'I!tP0I!tP,~!tP&E!tP%!tK-MQ@p!tK'K!tK4H!tK'Lf@Q2H!tK,LO2SA0O6Q@M!tK'L!tK0L!tK+A0!tK&H!tK4PQ@o!tK'N!tK4K!tK'Of@Q2K!tK,OO2SA1O6Q@P!tK'O!tK0O!tK,1!tK&K!tK4RQ@n!se&!#hC$!/F7%!so-6w!so'fiQ@Qf<Q6vQ5d!$k{$Q6vQ2S!#mX%6!sy$TQ@m!sy3y!sy2z!sy+eQ@Sf<Q6y!sy-y!sy3VQ@l!sy3{!sy2|!sy+aQ@Uf<Q6{!sy-{!sy3XQ@k!sy3~!sy170!sy+]Q@Wf<Q6~!sy-~!sy3ZQ@j!sy2!-yT$!sy,!#5p+!t#&YQ@Yf<Q72!t#,72!t#3\Q@i!t#34!tz25!sy+UQ@[f<Q74!sy-4!sy3^Q@h!sy38!sy29!sy+TQ@]f<Q78!sy-8!sy3aQ@g!{-'_!{-4N!{-'`f@Q2N!{-,`O2SA2O6Q@a!{-'`!tU/@`!{-,2!{-&N!{-4dQ@f!tK'b!tK4Q!tK'cf@Q2Q!tK,cO2SA3O6Q@d!tK'c!tK0c!tK,3!tK&Q!tK0!yY2h!zT2i!vb+yQ@ef<Q6h!yY-h!vb-O!+`T9!+0+$@tQ@y!t;3k!t;2m!t;+uQ@sf<Q6k!t;-k!ww3vQ@x!sy3o!sy2q!sy+qQ@uf<Q6o!sy-o!sy/!sp2s!sp2u!sp+mQ@wf<Q6s!sp-s!v$4Q@2e!#ut$f>f1g04RVf1Q2SQ2SQ6]f0O5O2i3R2Hr!s}$!7_L$3!vR'SA!s/&i3S4HAF!&,K$Si3T4HAF!#jT$Ti3U4HDI!sB%Ui3V4HDI!sB%Vi3W3Hms!s3$WpB212ti3X4__rc!s:$X!tD$Wi3Y4Hinv!s4$Y!&rx$n211100001012!s/$0!$R[$ti3Z3Hf!u#%Z!sSE[2H!uM$3[!sRC!s+$5!sL'0!sL-126000i3\1e!u-$\i3]5Hacc!uQ%]i3^4Hac!uK%^i3_4Hsok!s4$_i3`3Hfb!s3$`i3a3Hv!s3%ai3b5Hpin!sk%bi3c4Hsc!vg%ci3d4Hsc!vg%di3e2M!xi%!$R`$!+Ya$h!/%q$!,;Q+!-wt%!+q/,!+qA'!+qS'!+qe'!+qw'!+r1'!+rC'!+rU&!-so-2TQ82Q85Q86O4SA5Q!-sJ+A6O3SA7O3SA8O3SA9O3SA:O3SA;O3SA<O3SA=O3SA>O3SA?Q!-Jt1A>Q!-J>1A=Q!-1}1A<Q!,|p1A;Q!,mM1A:Q!,^#1A9Q!,NQ1A8Q!,>{1A7Q!,/M1A6Q!+ww-!ua,f0Q34Q:PQ:O!+wa4A5O4eQ!+wQ:Q!+wL9A?O3O4SA@eQA@Q!+wG$!+w7'A5Q:WO3SAA!+uq5AAO4SABeQABQ!+d%$!+/#$!+,g$!&od$!%N1$!%Mv&!%,M2!%MM12TQ!%MM-ACQ>SQ!%J%+ADdQADQ!%I|3!sN%!%I|0!%I@;Q!%I;%>O1SAEQ>[Q!%Cz$>_Q>aQ!%8~$>eO9SAFQAA!$/B%5dQ!%693!sF$O4SAGO!%69%Q!%641!u6&!%5p-AG!%5p$Q!%2-9!%0i5!sl'!%0i6Q>uQ>sQ>vQAFO1SAH!%0_7Q>xQ>yQAHO!%0K'AIQ!%0'3Q!%/~0AF!$_31!%/d7Q?0!tJ&J!$_~&!%/Z%Q?3!s@&K!%/UI?5Q!u80AIQ!%-?B!ts4!%,}8!tk,!%,}&!tc:!$k-D!%,c0?!%,c&ALO4Q!%'RB?<!uW5!%&EA!uW5!%&E7!uW-!%&E%!uW4!tR'>QAH!%%F,AIQ!%%/B!tR5!%$m7!tR-!%$m%!tR2!v{FAQ!vg%!$~B;?DQAH!$}C,AIQ!$}/??F!u56!$|07!u5-!$|0%!u54!t@+!${k>?H!t@6!$zR7!t@-!$zR%!t@0!vMFJ!vM&!$x&;AIQ!$we??M!t{6!$vf7!t{-!$vf%!t{2!$vf/?N!s~6!$uM7!s~-!$uM%!s~-!uyFP!uy&!$r}C?R!ta6!$q~4?S!ta/!$q#%!ta0!sf/!$pe2>O1SAMQ!$pA+AN!$pAJ?ZQAE!tG%!$o27!$np/AMQ!$nV7AN!$nV/?QAMQ!$nV%>O!$nV1?!$nV'AM!$nV=>!$nV,>!$nV$AM!$nV'AMQ!$mM$?!$mM3!$m30?Q!$lq1?aQ?bQ!$j&&?dQ?rQ?sQ!$KvC?u!x`&!$INN!$I40?!$I4+!$Fk-!$FQ3!$F70?!$F7,@7f4Q!#Kc&pB213S!s+$T!s+$!#{2$Vp!#K<,p!#K4,p!#K+Gp!#J}Gp!#Jwg!tl$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#JW$!#K,$dp!#J+'n200213I!s}%2!t-$!s'$i3f2b!t,%f!s+$!6$VO5!0[w%5!0[w85!0[w`5!0[w'5h!st%!/RQA!0[wa5!0[wOei3g3Q27!w'$gi3h3Q26!s3$h!#Q%Di3Q25!sS$i!xc7!sS1j3Q24!sS$j!sSEk3Q2!#Om$k!sSEl3Q2!#qs$l!u&Em3Q2!#r;$m!sSEn3Q2!#r8$n!sSEo3Q19!sS$o!sSEp3Q18!sS$p!sSEq2Q!uV%q!v'?!#Vt$r3AM!x<%ri3s3AM!x<%s!s`+0!t4;t3AM!x<%t!sSEu3AM!x<%u!sSEv3A!#U'%v!x<Ew3AM!ud%w!sSEx3AM!x<%x!sSEy3AM!x<%y!vfEz3A0!#WI$zi3{3Wao!s3${i3|4Wlb!#Wr$|i3}3Ww!s3%}i3~3US!&cd$~i403L5!wC$40i413L6!vN$41!x^D423L7!uy$42!sSE33L8!s3$43!sSE43L8!z5$44!sSE54L18!u'%5!sTE64L15!u+%6!sTE74L16!u,%7!sTE84L16!u-%8!sTE94L17!w@%9!sTE:4L14!u\%:!sTE;3L!#4t$4;!sSE<4L2!s4%4<!sTE=4L19!v_%=!sTE>3L1!uZ%>!{`D4?2L!v\%?!sRE@4L10!uY%@!tUEA3L3!u&%A!sSEB3L4!v,%B!sSEC3L4!u'%C!sSED4L1!#7P$4D!sTEE4L11!u+%E!sTEF4L20!tX%F!sTEG4L12!sT%G!sTEH4L13!x5%H!sTEI3L9!sS%I!x6?2!sS$J2G!uY%Ji4K2G1!s2$K!s^+0!s^82i4L3_H!s_%Li4M3SST!s3$M!yPEN3SPB!sS$N!sSEO3_H!tb%O!sSEP3_H!xL%P!sSEQ2_H!sR$Q!sRER3SSS!sS$R!sSES3RTC!sS$S!wEC!#EUN2!1M}%2!1M}82!1M}`2!1M}'2V!st%!#EU@2!1M}a2!1M}Oe!z#'T2A!{@%T!z`?!wN%U2A5!sR$U!sRC!yv2!sL?!yoD!yiKV2A!{>%V!sREW2A!{=%W!ygp<!yg&:!yg98!ygX!6Mn';!yg+9!st%!yg&!6Mn:=!ygb>!#L>P4X3HHIpB214Xi4Y3Hfl!s3$Yi4Z3HKF!s3$Zi4[3HIN!wC$[i4\4HOU!#5?$\!z?E]5Hstrm!sU$]!xTE^3H!#5n%^!sSE_3HHD!sS$_!sSE`3HPV!sS$`!sSEa2HW!sR$a!sREb2H!#5m$b!sREc3Hsp!sS$c!{+Ci4d2H!#6A$di4e4HGR!vd%ei4f2MF!s2$f!tAEg3_H!#35$g!sSEh3_H!#36$h!sSEi3_H!#A3$!#R1C!y>Ej3_H3!ss$j!sSC!sL$L!syEk2Zs!sR$k!sxH!#<JC!sL$!#5Re2!sL'ji4l2MP!s2$l!w6Em2M!z#%m!tRHL!sLH!ul~!ul1!u:%n3Hsc!sS$!#U|?!{g%o4El!/Jk$4oi4p3Eh!s3%p!xjEq3Ew!sS%q!sS=i4r3HS!z4%ri4s3HRZ!s3$!#UXD4t2H!#4V$!{B+10!u>;u3Hml!sS$upB0138i4v3HRG!s9$vi4w4HSPL!s4$wi4x3HA!~<%xi4y3HDI!s3$yi4z2!sm&zi4{1X!s1${!t_$Yi4|2m!#<:$|i4}4reg!uu%}o").
Qed.

(* IREGSL as pins *)
Definition PPINSL : list (Z * expr) :=
  [(1, EAdd (EVar 32%nat) (ELit 128)); (5, EAdd (EVar 32%nat) (ELit 80)); (7, EAdd (EVar 32%nat) (ELit 144));
   (17, EAdd (EVar 32%nat) (ELit 5888)); (24, EAdd (EVar 32%nat) (ELit 180)); (22, EAdd (EVar 32%nat) (ELit 5900));
   (9, EAdd (EVar 32%nat) (ELit 152)); (23, EAdd (EVar 32%nat) (ELit 96)); (26, EVar 32%nat);
   (25, EAdd (EVar 32%nat) (ELit 172)); (27, ELit 2147450880); (28, EAdd (EVar 32%nat) (ELit 140));
   (30, EAdd (EVar 32%nat) (ELit 88)); (2, EVar 33%nat);
   (18, EShr (EAdd (EVar 32%nat) (ELit 96)) 3); (19, EShr (EAdd (EVar 32%nat) (ELit 172)) 3);
   (20, EShr (EAdd (EVar 32%nat) (ELit 160)) 3)].

(* match_length's shadow byte, &match_length (SP + 208), match_length (var 35) *)
Definition PRDSL : list (option expr) := [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 160)); RVal (EVar 35%nat)].

Local Ltac disp_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DFsA6a_1.IREGSL, DFsA6a_1.HREGSL; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr]
  end.

Lemma disp_blkL : forall regs m1 m X,
  DI m1 m X -> AF m -> SPLL m -> IREGSL regs -> 0 <= ds_match_length X <= 258 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_fast + 0x320)) : word) m s6a_rom)
           (mkst R (mpcL (ds_match_length X)) m s6a_rom)
    /\ IREGSL R /\ getr R 10 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF HSPL HRG Hml.
  open_m HDI HAF HSPL.
  pose proof (ds6a_match_length _ _ _ _ Hsc) as C160. unfold cell in C160.
  pose proof HRG as ((Q1 & Q5 & Q7 & Q17 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q30 & Q2) & Q18 & Q19 & Q20).
  unfold mpcL. destruct (Z.leb_spec 3 (ds_match_length X)) as [M3|M3].
  - run_gen PPINSL 20%nat [false; false] PRDSL [(35%nat, 259)] [ds_match_length X].
    all: try solve [spill_rd | region_sep | bcond_close].
    disp_fin.
  - run_gen PPINSL 20%nat [false; true] PRDSL [(35%nat, 259)] [ds_match_length X].
    all: try solve [spill_rd | region_sep | bcond_close].
    disp_fin.
Qed.

End Walk.
End FXG.
