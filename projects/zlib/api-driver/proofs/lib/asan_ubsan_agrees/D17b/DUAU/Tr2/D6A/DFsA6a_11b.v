(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the match arm without the insert loop (f + 0x8e8 -> the loop head f + 0x144 or the loop's flush f + 0xc3c), made by                         from the ASan text D6A/DFsA6a_11b.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.108338-      ): the cut points; the registers (the kit's both MREGSL; match_length comes in a1, sym_next in t1); the reads' order, with the cell SP + 176 the both head stores (the statement takes HSPL2); UBSan's checks (window not null, no wrap, hash_shift <= 31), closed from the contract's ZRH6a fact 0 < window; the post is HREGSL alone (the both loop head needs no more; the site overwrites s8). No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_11b () := KReplay.lz_vm "#&$HI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt24list00C<!trZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'6a!vW25Logic3and00C9!tHZ2E17BitsLib2BR!u7n6Segs6a8s6a_segs!{j>Z!{EI1!y/yFdC56Stdlib6ZArith6BinInt1Z3mulC!|@x>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!}b82eq00!wZ~_!yb$!t-x<ds_hash!t1%!|?;2l!sB=3sub!sC=ad!}==6of_natC!#:|;lengthC8!uoZ7CatExec6wbytes!#6J^:SymEx2Expr2zw!~5x8dsh_roml!#9doKBase6a;rom_local6a!u~_6MemRel5cell!vo`8DSLayout8p!#3z%K!xu;3nat!#9@-!sE71!|+l6ZIface7arr_len!s~xget!vZh6p!#6N$!srjhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!|wn<DeflBlkApi6a:zsl_outA!#Dho!#30+6RZmisc!t&x3CST!v6{5rod!#4,g9!s7$_o!x1p!uz-GDo!ttf6mappedC!#IT7notK!#O<B2!#4'r3arr!#?,x8cs!|b&!t,x:cs_out_!#Dk{<cs_avai!}n$!#LA?!#Ktx<region_facts!#B+<pow!#C&=!#9Kh=p_pending_buf!#6qg6zp!}c$!srg5zp_inK!#S9;!wfy;BR_st_fram!#G034Znat5Nat2Z9is_nonneg!wm<>pow_po!sN'!#Jn74True00!sj<:pow!sf&K!#Yk@1I4!sj&9micromega:ZM!s1';!t#%!vD$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#]=<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A!t~F3!wG<8B!um&!sH6!zT-CZ!sT$Checker_soundK!#S~:1!x>=bool!#e{-!sF81!tZA=!tZ0C!{-<4find!#O~xapart_ij!tK6;ZifyClasses;rew_iff_rev!#?Z2Peano2lt!siB5mkrelI!#N$?0!#5U=6inj_lt!z$I5!#T>_FillWinMem5!v>$!uh,5Lists7ListDef3nth!y8=pro!#e;^3D6S@!#F`,_free:zr_!#=d$sK!tGA1!#E;eAcells_write_other!#4NE5!sJF3!#9PA!#3y6!#9P:2!y$D5Psatz06!sOK!tLO!#4aE5!sIE7!{<I!#8mF6!#a{8or!#9s7!uv85!sOK7!#BSgA!#U#,!#A;%!s}g8zsl_SIZE!#M:78eq_ind_r!sD86!sD%!#b;<to_na!#KVy9!#KV$p!#FRaTreesRodBtrees_rod_clear_wr!#9Am:!t5'6a3R!#T-`7RomRead<wr_ok_!#e-d!sw':!sw%reflC!#|f?;bv_unsigne!#<]x;rom!sM%!#WQg@!s7$_out!vLf!sz&>!sz,!vO$!ttfsub_franges_here!szf:in!sy'!#\?z7zrh_img!#6rE2!#6r75False!#>@a3DS68ds6!#4x$!#?2o3ZRFC>!~hm!$#c&1b3FXG4Walk=!zU%!#m3$S!xff=!#^5$!{U'!#qs[StoreOk<!tn&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#6@n!~|&A6a4AF!$+>x4SPLL!t#w5HSPL2!t$w6MREGSL!xQ\8PropExec4getrK!$6-C1!#Ok7!#X{$1!#9,@4BvWf!#>Jx?ds_match_!#zM%!t4x;ds_sym_nex!#e:z!t0&end!u9~trstart!$$[~sh_mask!t1y=!$%f'hift!$+<9x00I!#6GZ4LibA5ExecF7mstepsF00!|qfmks!#p<n!$7m%7s6a_rom!#:C~alk6nx_pcL!t4~Walk7nml0_st!#;Ke4cell!#6rwH!#6r$!tq^9!$-J$Tac6reg!#jk4!#^`22!#IW_!$?'%6BR!#lqc!#n`&;d!$#Eq:dsl_arrays!#3<k9TreeM!s0$tree_len!t{i9dsl_pendA!suh8d!#T2&!#Mdv5dsh_K!t%x9dsh_flush!#Cpx6dka_hiC;!t'h7!#Y?%:HIGHMEM_LO!u,y!#y@%s_amem!u3r8amem_rng!#50nRtCellsA9rt_c!s0$!u+kShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!#M12rwin!y0o!w2%E1<shbase!y4%!#aC75proj1!xRr9!tE&ok!xXq6uar_on!#V$\Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#OSA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#7h$!|1r7A_SHGOT!s}wVAR!#7[rSHB!$5r<div!sC<4lxor!$7}?3!x#n7TrApi6a6ubt_S8!#BwxUBT_!#pL=modulo!#cTdSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_ao!$%d59SatDivModCZ_mod!$6D%!$7[&!sWBdiv!sW2!xIm!$GP0zrh_W!#Q6wI!#Q6`!x2<hsz!t~w9amem_bndS!t+n4DS6a=ds6a!#]g+!t+r;!t+$!$d|%!t&r?!t&$!#]\+!t-s:!t-$ins_!#d;y8ds!t,&!u0r>!v8,mask!t,sA!t,$!#gS-!$'MJ!$=Z>3Pol01!#:Z=an!$Z5_!$cB,5zaluwK!#q<?5Instr5aluop03!#YFl!xo&Lz;update!wm$!$'eyset!z~~e@set!#mJ~!#mJ%<set!#4O+!xp_!$;t+@!wC-_sll!$P^<8eqb_spec!$<,;7reflect!$Kp=3eqbK!$=196Forall02I!#f-^!{C%8sideco!${yb!st+c_denot!#e}h3mkE!$oK;3app!#g4iNoVa!$k\`!ss,2F0!usjF0'K!xOo5K!#5bh4expr0:!stp3!stp2!stp1!wLp1!#9;F;branch_!sX$2!tNp3!stf6!#eA$!uBV5!sXT1!x:p8!stp=!stp;!#RNn!#UP$Sym6sh0_rd!#|7d3rdn!#B+i2ed!$l2C1!$4a:?!s<26BvBase=!$74%e_to_Z!#7%h=symex_read_!%'O=9mod_small!$U}A9and_morph!sOB6eq_iff!$IT8!$WQ$f!t;C6mkapp2!sLB3in!$Xn68ZifyInst7Inj_Z_Z!$XODapp!#Q~wsh_apartS!wF<7div_mo!#Zs<=mod_pos_boun!sMBneg!sM25!v0%PreOmega1Z;div_0_r_ext!sL>mod!sL'!$S{M3!$BrE7!#De<ltb!#m?<2!#^5<ltb_ge!sFAlt!wI=ad!uc$!#Dr_!$A=%!~#%!}'$atC3!#ig$7tactics<f_equal_help!#F0bAux=lxor_m1_mod64!#H@B1!#GJe9scs!#GKn=!tj%_o!$cG$!szh7pins_okI!#:~n0!#94jv!u\j8vb_go!#Ipk8f!sup7rg!su$I!#C6l!#OIf7flat_ok!#NV<s!#Yl`!u&'sok!t5@fst!#>aJ>Riscv!sE+8store_ok!woi>!#>d$!s{'!$@i2!$mY%e!$loEe!#<TA7!$nh%!znj!yw&!zn]!$BQ,6acc_in!sqg<rng_acc_litZ!$@H~alk4FRsd!t2~Walk3FRs!t1~!t1&f!wAg3rng!w8~!w8&w!w8~!w8'w!|2_7!|2%F7accs!#3-a!sr'8run_accs!#GKv5dfsCA!~ui;entry!%bX$!uog<symexF!%#t%!#8gd9sym!%dF%!#Urp6!stpA!#=Nfs!wR$!$2_]!sr51I!wIp!#?9f3run!%iX=N00!$4e@5bv_eq!#@jfreg!~Nc!w5+_reg!#D9jchanged!stjsr_pi!$Mk`!u\&5sr_i!#Ctginv!w?i4s_pc!snf9mem!#Ned!vF+_log!#]hRZ_to_le_!$l~$!$4{v>DI_st!$'Rv!t2,B!t2%!#xD/!t6w;!t6%!$%Ur!$Hv,9AF!$qSc!%dH%D!v#%_!xQ1!z#_!#Y3$;!$z-,!sufA!$z}-later!%>M9x!%Iuy7DI_eq!$b8g@cell!%7V-!#6Lh:!$aA$_sub".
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
  ltac2:(KReplay.run1z (kr_t_DFsA6a_11b ()) [] "#'Ytp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=g004aS1>Q1:O1g005AS1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1@g008;S1Af4f3f2O<g009ZS1Bg00:5S1Cg00;<S1Dg00<WS1EQ!uU7=5S1F!s7'F!s%7!sA+!u|&GO1!s$3S1H!s;7IQ!tC7!su'HO1S1J!s\5K!s\:FQ!sT7Lg00=ZS1M!vK:Q1@O6S1N!vp1g00?2S1Og00?OS1P!sV$O1!tH$!xT$QO2S1Rf4f3O;Q!vq$A4S1S!wdFQ1@Q1Af5f4g00BLS1Tf3!xM$ClS1U!s2&EJS1V!s2&FhS1Wf3O1O?!t8%HFS1XQ!y6$H`S1Yf3O1Q1Y!tr&O3Q1BQ!sG'J@S1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00KcS1[g00L?S1\!u,&AO2S1]f3O2Q!sB%\S1^!u<$M9S1_g00MYS1`Q1:f3O2O1O2!s_$O2Q!ztH!v6%g00N9S1af8g00OAS1bf5O1f4O3Q1af7Q!s6,f6O<!|I%!s+%f0Q1CQ1DQ1IQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00PK!uEC5flushp,2ra!uR-p,2HHO<g00Qi!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+SIS1cQ1Df@g00TRS1dp,1pO!#5}$!#4k$U`S1eg00V?S1f!s8$V^S1g!vA$Tf?O1!ua$X6S1h!s:/O7!w&$!t'+YNS1i!t'-2!#9d'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9ZZS1l!t#'jQ!se,V!se1V!se-g00[fS1m!sj']7S1n!sj%!vm&1SQ1W!sX$6!sV%^CS1o!sV$!sH$!sD'4!sD%_RS1p!sA23!sA%a5S1q!x#MAf@!sg'<g00bQS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00cjS1sf[O1Q1B!sn%!s3&g00eHS1tg00fUS1u!tyBWfZO1O8f\f[O!#Lw%gnS1vf[Q!#\}'@O2S1wQ1@O3Q19g00i8S1xQ1XQ1;!u4%f0O1g00iQS1yQ!#eC$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00j3S1}g00kGS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00lfS21!s`+O2O1S22g00nGS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00ojS29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g010H!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g011jS2JQ1jQ1E!$6=3!#{N$2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5h3F!s+1!$7O'!t;&RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g012GS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g012cS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb246S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/5BS2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg016MS2{!$AW3!$G;<^!$H38!#90$|O1S2}!#5+-~!sX-7!s9$30!$IS<!#:B'4O1S3!#9|61S32O2O2S33O6!vA1Q1R!un&g!un&e!un%dO3S34p+01f!$CiN33Q2~!sx&h!sx65Q34Q1T!s~%1Q1U!s0+V!s0+W!s0&O?S3!#w1$!#C'$Y!sH+!$>{8!sE+!$>~5!sB+!$?%0S37O2g016h!#@>S!u`$p,2HH!v\$!t/$!ud$!ub$p+01`g018IS38!#Ab2f!w\$2S39O1S3:!#;L&_Q39!s>%;Q!s[&:!v^%2S3<O1S3=!sQ-!s7$>O2S3?Q38Q25O1S3@!sG&26O2S3Ag018nS3BQ1jQ2NO2S3CQ!#?b%jO2S3D!sU'NO2!s?&2OO2!$D8-S3E!tC'!sY$Fg019VS3Gg01:2S3H!t&%f1O3pB0000i212HapB0121S3IQ3FQ3G!t6'!t'/!sF$J!we$=g01:VS3Kg01;6S3LO1Q1>Q3LO1g01;bS3M!sK%<@S3NQ1=f!x&$Of1g01<^S3PQ1=O1O4S3Qg01=<S3R!s8$g01=ZS3Sg01>>S3T!s;'>iS3Ug01?HS3VQ3Vg01?hS3Wg01@HS3XQ!sQ&Q3UQ!sG$Q!sB%lS3Y!tX%AWS3Z!s1%B:S3[!u>$3O2S3\g01B]S3]!xb$~O2S3^O3S3_g01C@S3`Q!sT&!#Dp%2S3aO4g01CgS3bO7Q1yQ3VO1Q!tU9Q!tP$Q!tK$Q!t;$DGS3c!s4$^Q!s/&!tJ$30O2!s1'2O2O3O3S3!}<$eQ3`Q3aO4Q3bO7S3fO8g01Dj!t>,WO2S3gg01ELf0f2g01F>S3hg01FXS3ig01G8S3jO2Q1XQ!s6%Xf0f2O2Q3jO3dg01HD!uw$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!ya$5i264__x2!s4$6!yL%Q1[Q1\f0!w+$f!#EM&\f1Q33O2f2!z'05!s+$6f0p+01k!}z$!}[$O3i277__arith!tH$7i286__sat4!s6$8i29!s6%5!s6$9i2:5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!ta%!#39&O2S3l!~2&eQ3:Q3;Q3=Q3?Q3@Q3AQ3CQ3EQ3IQ!|#'!x'$KQ!{x/Q!{s$Q3Of1Q!{s%!s}$mO4Q!{\&Q3S!yP9!yg@!yP%\Q3aO3S3nQ!zg,F!zg+o!yI+p!ze,pO8Q3gQ3k!xG%!x;%!x2%!x&%!wz%i2=4__x3!s4$=!uU,!$Nz$0f!t/$q!yY$!s9%1f2O2!uS%r!x75!s+$=f0!#<Q%_!#6-+jO2O1S3s!xW%+01_O!x7%7!x=%!x3%!x&%!wy%!wq%OCQ2{Q36Q37Q2{!$8:$Q34!$H7D!#7z&!$H:+!s8+!$?`,!sq$!$@C8!sg4!s8,O7S3t!sj1!$9r8!sj4V!sj0u!sj$m!sj'!$4i5!sU'6S3v!sS$o!sS%!sJ$!sF-4S3w!sF$p!sC63S3x!sC$q!#>lL!#>S%!sj+<S3y!#q4,!s=&!#>jA5S3zO2S3{O2S3|O2S3}O2S3~O2S40O2g01HcS41!#=}]Q1fQ1kg01JAS42g01JlS43!s<%O2Q3Dg01KDS44g01KiS45Q1=Q43Q1_Q2Ug01LHS46Q1fQ29Q3!wi$29O2S47!x4$j!s:&1jO2S48O<!~|B!~s4!#;I$!~a,!~J@]!tM,9g01LjS4:!s<&!tO%;!~G&!~7;Q3Df0!|cH4Q42!u}$k!$VZ&!s%2kO1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4B!#@,$!#[9$31O1S4CO2S4DQ44Q!w/1Q46!vn&48Q4BQ4C!vw&!sX%E!vw~1=Q4;Q!vg+!t?%F!vgC4!vgLO@g01MQS4Gg01N^S4Hg01O:!w{$=O2S4IQ1fg01OZQ33!{C%2sp!{H1O6S4Jg01Q3S4K!s`%Q29Q29O4S4LO4S4MQ4HQ4IQ1kQ4JQ4LO4!|L$QSS4NQ1Dp!#IO$!#5iFg!#5i3!s8$p!#GP/UQ!#GF4g!#GF%4OO1S4P!#Fs+!s7%QO2S4R!#GI/fO2S4SO1S4T!sT-S!sl%U!|My!uq&O2S4VQ3`Q4V!xYC1[!vN,!sc'!xk=S4W!xn/S4XQ4PQ4RQ4TQ!uJ7p-0Q!#>l6NQ1=f!tu$Y!#>_Ag01RhS4Z!#>{T49!{^$\!ux&g01SLS4[!sX7f3O6S4\!#FfJ49Q3`!t$,S4]!#?TBi2>4__p!#Df$>!v4&1B!#LN$f0!#DX+29!v5%^!#?C3>f0Q2X!{L+fLO3!wl;!wi/!wfAQ!#NF$1EQ17O1S4_O2S4`Q!#NC'4_!#NC+JQ1j!s7$S4a!#NN14b!#Mi%!#N9$4_!#N9+!#N3%4c!#N3/!sh0!sF$d!v3'!#N9%T0S4eQ3Lg01TPS4fg01U<S4g!sD%UeS4!}z%kO2S4iQ!s?$Q!s:&!$gR%2S4j!s9'!}C$kO3S4lO3S4mg01VNS4nO2!z['O3S4o!#FN2!s+%mf2!}C'O4f!}O+O4S4p!#F^B!zx:!zF:5O6S4q!#G;Hg01W:S4r!uo$;!#G>&4O2S4sO3S4tO3Q3`g01W]S4u!sL&11Q2M!uc%v!z}&O7S4w!{_,!#HuVag01X@S4xQ4t!#3w&!#P@H!#IW&!u=&VQ3aO3O3S4yQ3`Q!u,,8O3S4z!}#+{O8!#IWH!#IO$!},1!s%%Bf3!#I]&!#ms$f!#xz$!#l}%4|!#ZF$f!$5M%f3O2S4}O!s['!s=%!#60$f!$rY$!{}3!#J84!~#,V!#[w+!#:>/!$1<%!~C'NfoO6!~E5i2?!#Oc$!sB%?i2@!s6%!sL%@!~eS!v8,!{i;!#OE&!{o/!{{:!{xZ!y>Ad!#Oa,5O2S4~!y~'!|X:4O6S50!zF/!{?WZ!v2$~Q3^!|[$!#8B+!s}+4]!zIP>S51!zF-BQ1[Q33f1!#Uq$!#V&%2!#ZA$5!#8d-2!yrB>S53f0Q2P!#VD'lf!yh$aO5!yW5!y75S54!#8yA4`Q4bQ4cQ!#7R0!yI6Of!#6?33!yB-!s2-!yD\!#5{C!yA$31O2S55Q3`Q!#5E,!y%anQ3`Q55!#5=P!s[$!#4n'!#4kVS56!#4n6f!#4_&Q3r!#4H&f3O2S57!#4>KS58!$&:$33!yS$O2S59!#Wi4mO2!#jS$nfVp+01b!#4H6!s+$?!s+$!#445S5:!y{B1=!s%34eQ3LQ4f!#=y/4>O2S5;!s:1=O2S5<!s:'iQ4jO3S5=O3S5>O3S5?Q4nO2!sw3!sl3<O2S5@Q4kO3S5AO3Q!#>c15BO3!#5z8NQ1=f4O2S5Cf2!s5&5O2S5D!#5w$!sL%!{a%f3!s\06O2S5Ef6!|$/S5FO4S5G!#GGDXgS5H!{1V!#<k$!#f3$!|>$2SO2S5IQ3dO3S5J!s-$!#Fi05K!#=gP!#?~'GO2S5LO3S5MO3S5N!|T$J!#?i+5O!#?iaQ4xQ5M!}M4!#bT\oQ4sO3S5P!ty$I!ux+Q!#9Ie5I!#9I+!#cF'5R!t$+!x=W!#Ai$!su+!sSA!uL%!xF-S!#4E$S5T!#4LPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%CQ!~:4g01YKS5U!#4g$Q1\f5!#h^$5V!#jL$0!#eN'!#C&&4O2O2Q5VO2O2S5W!#C&1!||$X!#C&'4!s7%Yf7O2S5!$3W$\f8!#<L%[!sD%\Q!tO'f4!#CZ-5O2O2f6!tP+6!sl%]!~@%^!#6Y3!#6eBA!s+$B!s+$C!#gI'!#D3+!#6h,kO2O1S5_p+01l!#DM/m!#DM06fmp+01`!#=~$:!#759!#ZQ0@i2D1A!s3$DQ2{Q3tQ40Q!#bdc4<!#_:&fQ4<!#PD'!$:m%!$9L$5`O2S5a!#^_9fQ29Q47Q4<Q5`!#^_%!sX%b!#^_~!#V#']!t?,c!|R+!#Y+95a!#bHQ4<Q!#ah&5`!#_m$5d!v#9!uv%5b!#a`%!#aU~!uh$cQ4:Q!#aJD5d!#aJLQ4GQ!#`C'4<!#`C+Q!#`>-!#n6<g!#n63!#`45Q!#X%B!#dca3`Q!#hAD1[!u5$j!#^s>!v</S5e!#^pW!#^fC!#GO;]Q!#]o/!#]BD!#EF&f!#]=+!#KI$!#]=&!#]36S5gf0Q2\!xD+fH!#]6g!#K;;!#DD1!#[H%g01YeS5h!s1%ZN!sT$jO2S5!#D=$Q4kO3!#CZ5j!w/,!#ZpDw!#@8e4s!#J_P!#B54!#Xv$5k!#Jx/S5l!#Xhc!#XH+f3!#X=,4}!#X1MS5mf0Q2Z!#X44!~+$!#X4%!yA'Jfk!#JjTQ54Q!#Jmd!#It'!yJ$Q5iQ5<O3Q5=!y=,5BO3S5n!y8+!#H`CQ!#FJhL!xB+o!suC!#EjD!#E2a!y}%!#E2+!#D]+p!z-VA!#DM$!#DE:Q!#C^+f5O3Q5ZQ!#C+05X!#Bx%!#BebS5q!#Bh4!#BV1U!#BV,!zo'6fi!#BVT!s-$!#BQ$uQ3~!#BQe=!#BQ,=!#BQ+QO2S5r!#BDB=Q1Q!#}v&!sX$s!#BD~!#BD0!t?%t!#?YCr!#BDR=!#BD'1Q!#BD%u!#BD9!uv$5s!#BD~!#BD-t!#BDIu!#BDZ=!#BD9!$0h<g!$0h3!#BD5MQ!#@@BQ5fQ!#><$a!t<+fD!#><~Q!#=F,!#Yx/!#YR%2Q3m!#hbg!#bDB!#Wm$!#b9M!#7q,!#=@XQ!#<G$^!$J/+!xA0!#<G%!wL'Ffg!#<G~!#<G/!#;h,!#mP45Df4!#mP;5F!wgE!#:S9!#\}T4~O3!#Yo$!#\l,!#CWf~!#CW2!#;ae!#:=,Z!#:=9V!#:=,!xe'6fe!#:=_vQ3}!#:=e?!#:=,?!#Uh/GO1S5vO2S5w!#:EB?Q5v!#Uc&!sX$x!#Uc~!#Uc1!t?$y!#7ZCw!#:ER?!#Uc+v!#:E%z!#:E9!uv$5x!#:E~!#:E-y!#:EIz!#:EZ?!$7$/[7!#:G+!$CE9g!#n3$!#:0+I!$Cy$!s\DO6!#:WK!sn,f<!#:WI2fe!#:[S!#U'l\!#5MI!$AK%gO2O3S5{!#:L;!y&@{!#tk1!#V=F!#V:'f1!#f@'2gO2S5|!#t_&!$M#%!s=$!$2/2!$4a,f!wb,>!wb<!#:k<1!$q0/g01\NS5}O2S5~!tC$eQ54!#X-$!y|$!s7$:!s\%!s7$Q3>O2S60!sS&!#;\L!#Pw'5>!#s~8<Q!#se5O3S61!#@kB!#<A$C!#<A-S62O4S63f1Q!$S<F!#s5i|O2S64!#s5$65!#s54!yoG65!#<ui!tm%aQ3oO3S66!t&$4!#='2!#qi\64!#qi+a!#>&3!#SZV{!sr1!sS@!uF%!vw+!#T+$!#?DTQ!#C8/!#q/,3!#q/$67!s-&8!#q2&5|Q67!}f'57f4!$,|'5!$]9$3O2!#TJ+3!~+$!sK'5Y!$50$!#TKL!#@}&!#@s'!~Y'6!#@_,7!~c:!#FD1!tb$5~!~5&Q1[Q60!$},,O2eO>!sR$!#A'$wQ3|!#A'eA!#A',A!#A'/5O1S69O2S6:!#A'BAQ6!$SV&!sX%;!#A'~!#A'0!t?%<!#>@B6:!#A'RA!#A''69!#A'$6=!#A'9!uv$6;!#A'~!#A',6<!#A'H6=!#A'ZA!#A'/]\Q1}Q20Q1}!$^@%!$sb$i!$sb%!#A$&O3!%&q-!$QK6f0O2S6>!#Tr$!s3%?O7i2E1!$nk$Eg01^:!%;4'!#AO&1S6@!tK+!tH%!t7=6>Q6?O7!sv%p+01EQ20f[O6!se,h!se>2q!#V`%2!tm$AO7!#WD+i!s^A6Ap!$t4'f0!$SZ5h!$SZ%6BO1S6CQ!$S+'6B!s>%D!$SW/gO2S6EO1S6F!sQ-E!sQ%GQ!$QQ0Q6CQ6DQ6FQ6G!#Di>r!u:,f8!#DjI!t%A!#XC7!{G4Q!#DiY50!#;3An!{s$!#DS54{!$@6N!$@3-f!~T$3q!#D$2!$&L,2!$G$4!#8o0>f0Q2pQ2q!w6-:!$iz;!#D><!xEB1Q!$A=2mfUp+01b!$A=H!xJMQ56Q58f0Q!$;r6n!$;r&of!{P$c!#ZeU!tXA!#Z\1!#EK9!$:$$!#ZJ,!$9{85Df5!#Eb-H!$BxF!#ZqZn!#Z[:5T!#YeZ!v+3!#AP-4!#AH%I!$3Y'S6JQ1[Q3qQ6I!{6-3f4O2S6Kf5!#AY'6!#AY$4!#AY0!{]-4O2O2S6L!sZ+^f5f6O2S6M!#AqR!#o>$!$sB6lO2O1S6N!{4$!|P17p+0!#9s$bO8!yx:!#[n1i2F2Zi!s4$FQ6@!#8X$o!#:d+!%/H&f!{#%eO3S6!%~Z'!#7,$1O4e!sg$!#BX$xQ3{!#BXe@!#BX,@!#BX-2KO1S6PO2S6Q!#BXB@Q6P!#BX&!sX$R!#BX~!#BX1!t?$S!#?mCQ!#BXR@!#BX+P!#BX%T!#BX9!uv$6R!#BX~!#BX-S!#BXIT!#BXZ@!#o|8!%Fk+!#?^24Q!v2$H!$+p$^V!%xq$1_6!#?Z-Q29O4i2G1ipB012Gp!#]7/AQ!$iMB!#>}+m!tY,!#>}K!#pBX!s%%!#W'2@Q4m!#W'3!#l7=!#8e'!#8>,!s20!#8}7!s+$6H!s[3!#9B/5Q3mO4!$U%^!$Zg87O6!#^kJ!s/%!$K6$6O2!%+Y,5O1O2O3S6UO3S6VQ!$Ugm!$l{%!#YG$LO2S6W!t#&S6X!#X`h6WO3Q4xQ6U!t$+Y!#C]/!#nga>!z#61Bf5!#:p%0Q6K!$dG'!#HH$!&`r$X!y,$KQ6M!$3-$6L!$3#6!$'RH>f0Q2kQ27Q!%p}'!#uf%!$GB'!#JX,!%m|'!}5-:f[f_O9!}9:!#v,r!}E8!$VA%?O2S6ZQ5?!}P'!sM26Z!#aq8!}nD!$V'$7O2f8!}@-4!}uH!sh/8!sh2!s2/!#DB,8Q5E!~1I!#D:Y!}@%!#woM!|`E!|$-!$R%$!#wi`i2H4__x!#SE$Hi2I4__x8!s4$IQ!y+;5UQ!#E9$!|K$5]O2!#E@,29!$Pc$!%e{%f3!&dF$^f8f9O2!|W&M!&d[&5[!$5?$!#ET&5!#ET-6O2O2!&e,,7!xG$5!#EN;!$5rO!s+$H!s+$If0!}O3mO1O1!#`z1!}\4m!}\66fYf]p!#aC+=!}f:!#F41Q1pQ!#E]43!#E]-yQ3zQ2{Q1sQ34O!&5e+!s4$S6[Q1!&07A!%ON%!%6}'8!%7l$O3S6\!sc$vQ34Q3lQ33O3S6]!&&|1!#[L9f1O4!&'95S6^O2S6_O2S6`O2g01`Vg01an!sb$Q34fxg01c!%NG+!s'$!%NG$g01dY!t2&!tS$BQ1[!t;$g01ehS6aQ18!#LX$b!#Df%bQ60!yD$nf1!#PhM!#?U5!$H>'!$Gp,!#p%44l!#p%7c!#591!#oW$!#4N-m!#o|0d!s5/O!$sbw!$m6$!#l6I3aQ4:!#=0%55Q6!y4$e!#?0h6eQ!$si7!#>zW_Q!$ne7!v?;f!umM3eQ3dO3!uj+S6f!#o3e!{&$f!$Po$2Uf1Q57!#Sb$gQ1[Q6Kf1O2S6hQ1[Q52!#TX$!%j8$[Q6!#o<$2Uf4Q68!s\%j!#nrNQ!#Sb&!|G%7!&pr%!#ns$!#Sd%!#nsGO2i2J2Hx!uV$J!s+$0!#N>A!#]H5kfSp+01`!$w_I6k!t1B!#]K>!up&!#^b$a!$r0U6lO8O5Q2{Q6[Q6`g01fR!#6v%4eQ4IQ!%=%&p!%c#$!#W~,d!#W~$mO4Q3KQ4IO1S6nO3S6o!#5Z&p+01Xftg01h3Q!s=&p!#5b3iG!sB'O2Q6kQ6lg01jY!t?%6mQ6n!s1+!%QTC!$'i>!|/@\!#|#1!{q?!v/$[f0f0O2!zT%!%Tp%O1!wF:!#F00!%SjF!#h?>!#`,D3n!u?H!~2%!}x'[Q3qQ3q!uJ'!|x%f0Q!%Ql%O2!uSGO7O9!#Tj$kmS6p!y[6fQ3>O4Q6nO3f!%Lt$m;Q33!#\g-!%DQ3p,2HL!#;@B!#Lt2!#:L3!s+0!#RU%4Q6d!#HF@!sO,2!#H{0!#G}[!%/hW!#QW$}O2S6q!#;7Y6q!#SY+2|!#SY&r!#8X'g01n!#Ts7O5!#;abr!#;ar6q!sr3!w3:6f!#W@:6O6!$'NZ!s+$!#S}35UQ6gg01o?S6sO2Q6hQ6i!s<$jf7!#S^S>f0Q5U!#DK%,1Sf7!#;k$7!&+A%g01o\S6tO!#qr$!sQ'!$sd+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&%}&!sH-d!sj2n!sH35~!sj2!#Jt'!sk,l!sI$6sO2!s$/!#;-'7!#=p4!#jVGQ!#493!#J#%4!#4P2,1SQ6t!s>4!&/+/!sC5i!sC?!$Tq&2_!sC5!&,e-!s`5!&,G&5}!s`6!&+_-!#6N$!s$1f1O2eQ6pg020f!%T,>!sO$O:!#A+-O8Q2{Q6\Q6_Q19Q1xQ6p!#N9IgO1O8Q6bO2O1g0228p!#et&ip+01j!#Mv+f1frf1f0O2O6!#BQ/6\e!tM$]Q6^g023e!sW$!wx%!%wg1flO6!#O/$g0256!t:,!t50m!t5&5!uZ04!#Xk&yefj!s4'!s:'6!tC$[!s3$!%}aN35!#A/%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#XI$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%\t$hi2i3Ha!sy%ii2j3HS!%u^$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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

(* DeflFast6u_M.fml0_st in the code's store order: strstart, match_length, ins_h twice *)
Definition nml0_st (T : deflate_state) : deflate_state :=
  let str' := ds_strstart T + ds_match_length T in
  let c0 := arr_get (ds_window T) str' in
  let T1 := set_match_length (set_strstart T str') 0 in
  let T2 := set_ins_h T1 c0 in
  set_ins_h T2 (update_hash T2 c0 (arr_get (ds_window T) (str' + 1))).

Lemma nml0_eqL : forall T, nml0_st T = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.fml0_st T.
Proof. intros T. destruct T. reflexivity. Qed.

Definition nx_pcL (sn se : Z) : word :=
  if sn =? se then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xc3c)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x144)) : word).

(* the both MREGSL, match_length (a1, var 41), sym_next / sym_end (t1 / a4, vars 42 / 43) as pins: S = var 32,
   SP = var 33 *)
Definition NPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43%nat)].

(* vars: 35 strstart, 36 W, 37 c0 = window[strstart + match_length], 38 hash_shift, 39 c1 = window[.. + 1],
   40 hash_mask *)
(*       , the both image (EVENTS-<11-15 pc>       /       , 18 first reads): strstart's shadow byte; strstart;
   match_length's shadow byte; &window's shadow offset (the cell SP + 176) and that byte; &window (SP + 184); W;
   the shadow bytes of window[str'] and of ins_h; c0; hash_shift's shadow address (SP + 136) and byte;
   &hash_shift (SP + 144); hash_shift; the shadow bytes of window[str' + 1] and of hash_mask; c1; hash_mask *)
Definition NRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat)].

(*       , the both image: UBSan's checks (window is not null, window + index does not wrap, hash_shift <= 31)
   leave side goals behind a run; they close from the contract's ZRH6a fact 0 < window (HL) *)
Local Ltac ub_side := solve [ assumption | lia | zcond_close ].

Lemma nx_blkL : forall regs m1 m T,
  DI m1 m T -> AF m -> SPLL m -> HSPL2 m -> MREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T <= 258 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T + 2 <= 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T + 2 < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask T = hs - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift T < 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T < 2 ^ 31 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window T) j < 256) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x8e8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (nx_pcL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (nml0_st T) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ HREGSL R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12; 13; 15; 16; 17; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_11b ()) [] "#IZLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4p'5g026Dg000SS10g00=5S11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g002;S1?Q!sv&8!sd%@O1S1ApB1!t9$BQ1Bg002]S1Cg005AS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1Eg008;S1Ff2f1f0O<g0270S1G!s]:Q1EQ1Ff2O8g028KS1H!sO%5flush!sI$f3O4g029dS1I!sC%2spf4O3g02;>S1J!s;,7O3g00HFS1K!ue$2<YS1Lf8g02=`S1MQ!vo$<WS1NQ11Q!w&%OO1S1Pg02>CS1Qg02>_S1RQ15Q1PO2dO3O2g00OAS1Sg02?BS1Tf5O1O1O3Q!t6$Q1Lf9Q!t+$Q1N!w^$1!wa+UO1S1VQ1QQ!sz&V!sz&Q!su$@hS1Wf6!su3:!su4!sx,XO1S1YO1S1Z!s}-Z!s}0BJS1[f7!s}%g009ZS1\g00KcS1]Q!ut&!sv&^Q1Tf8O1O2Q1]!s2&!tG-!y^$_!sQ%`O2!sL$g00ojS1ag02CkS1bf9!se&g00L\S1cQ1cQ1bf:O1Q1Tf:!sD%N!zq/d!vt$?2S1eQ1dg00H`S1f!y/$O1O2S1gO2g012GS1hQ!sw+;!sw%;!sw%!sj$11jS1iQ1d!uM'1Q!vA%jO1S1kO1S1lO2S1mO2Q1Kg004CS1ng02EMS1of<O1g00L?S1pg00J@S1q!tS&!sv$3!t[%rO3Q1\!v>$ag02G0S1sf=!tT%hQ!s2%!sV$!}1$t!vE%!sV&Q1Wf>!sQ+!s2$Q1m!sI2[f?!sI+!s2$!sI+n!sL+f0O2S1uQ1hf0Q1g!sh0g00X6S1vQ1ng00BLS1wfBO1f1O3S1x!t#&x!wJ'2!xE&yO1S1zO1S1{O2O2!~a%i201jpB1120f@Q!~[H!}|&CfBfAO<Q!z%$:5S1|g00;<S1}!tG-!s%/1!s/-!s%52Q!|L%~O1S20!{2$!s$+S2!s50!s;'2!t7:!t1$2!sI$3!s\54!tm<!sT75g00=ZS26!v'=O6S27!vP1Q1eg00?OS28!yv/7O1S29O2S2:fCfBO;!v[%A4S2;!w?MDfCQ!x_%g00ClS2<!s2&EJS2=!s2&FhS2>fBO1O?!yM$K!yr$ffBO1Q!}0,3!sB-q!sB%q!sB-!s?$28!s?$!u@+O3O2O2O2g02HTS2?Q1>Q1>Q2?Q1B!s%$\g02HnS2@Q1}p,3RNGg02J<S2Ap,2fxfHQ1MQ1<!wM-1!s/1!s58!y?+!vc$BO1S2CO1S2DO1S2E!wu'F!x03!s?'GQ1QO3S2HfFg02KCS2IO5Q!ta'1g02L]S2JQ1WfEO1Q1[fEO1O2f0Q2IO5O4!vG$!|+NGf0g02NCS2K!sp$<!sg$!#;_A0O8S2L!sP$ng01KiS2M!s1$2OjS2NQ1}fI!#<Y%5!~h$p!sd&!{784O1S2OO1S2PO1S2QO1S2RO1S2S!v1%TO2S2Uf3O2S2V!su$cf4g00M9S2Wf3O1O2!t,$O2S2XQ!tM%6f5f4f3O5!#3D$!#?,%2Y!#3S&11vpB1121i221w!s1$2i231a!s1$3!y3%Q2S2Z!#=^+1O3S2[Q16Q15O1S2\Q1Kg01FXS2]g02RMS2^f0g01T0S2_Q2\!#;u,!uZ$`!xJ&aQ!sE0V!s=&b!s=1NQ2OO1!sB$!s?1P!sV&c!sV3!#4B$d!sE&e!sE41!#4i$2f!s}8NQ1jO1S2g!sf&h!sE49O1S2i!sa91Q18O1S2j!t&;2!tm&kO1S2l!t2&mg01:VS2nQ2\!}h$!s$0S2o!s,%p!}|$SZS2qO3S2r!#?y+3f1O2S2sQ1LfJf1O2O3!xQ'41r!x;$4!~e%O2O2i251MpB0125O2i261R!s3$6!|N$1|Q1}Q22Q24Q25Q!#6%32:fEfDO;Q1\Q!#5]NGfFQ1w!}d$2<!s,%=!s,%>!}$$!#5N0E!#5N=E!#5N:E!#5N6!tvSHfGQ1wfF!tv%!s,$=!s,%>fF!tv4F!tv>F!tv;F!tv5Q!#7?6Q!#7:,!#5R'LQ2HfJQ!#5f0Q!#5a$I!#5a$I!#5a_Kf0Q2K!sk$<!tS$!#58%Q2M!s+$NQ1}fM!#5-'!#3S&!#3N$!#3I$!#3D'Q2[Q2\Q!zi+!z`%N!z`/!z[3!zV'!zQ-!x,OJfIQ1wfH!x,%!s,$=!s,%>fH!x,4I!x,>I!x,;I!x,6!s{/J!s{>J!s{;J!s{3!y$MPQ2HfN!y$9M!y$%M!y$`O!y$%M!y$@Q!y$_R!y$R!w2+L!w2>M!w2;M!w24!s]/N!s];N!s]1!wgMTQ2HfR!wg9Q!wg%Q!wg`S!wg%Q!wg@U!wg_V!wgYqfP!vl;Q!vl1g02T:!#9pCSfRf=!#L3%2UES2t!sY/fS!sR'fRO8!sK%VVS2uQ1}!sB%fR!v{$g02WfS2vfRO1!s5%YCS2w!sM'p!sM+0eHS2x!tY+fS!yy$g00gnS2y!sz%g02ZRS2z!z<%2yfSg012cS2{p,1pO1Q2:O3!#[#$i8S2|!uy$A!sw&0O1g00iQS2}Q1@O1S2~O3O1S30Q!sP'fUf1O1Q!s?%!#=l&71x!wL$7!wL,!#46&!v22T!v2+S!v2$Q!v,%!s=$fS!z&%2vfS!v$$Q!u{%T!sV&!sC%!uv-T!u[+!sf$Q!ul-TQ!ug3Q!u;/V!u;4!u65!|`MYQ2HfW!|`9V!|`%V!|``X!|`%V!|`@Z!|`_[!#;KR!xE1V!xE+U!xE/W!xE$V!xE+V!xE/W!sV$V!xE5W!x4+W!xE3W!xEAY!xEG!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!z1M]Q2Hf[!z19Z!z1%Z!z1`\!z1%Z!z1@^!z1__!z1S!w{$Z!w{$Y!w{+Z!w{/[!w{$Z!w{5[!wj+[!w{3[!w{A]!w{E!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!yRMaQ2Hf_!yR9^!yR%^!yR``!yR%^!yR@b!yR_c!yRSvf]!wf/_!wf$^!wf5_!wU+_!wf3_!wfAa!wfC!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!y1MeQ2Hfc!y19b!y1%b!y1`d!y1%b!y1@f!y1_g!y1S!wZ$b!wZ$a!wZ5c!wI+c!wZ3c!wZAe!wZA!t62d!s}+d!t63d!t6Af!t6>!xhMiQ2Hfg!xh9f!xh%f!xh`h!xh%f!xh@j!xh_k!xhS!wE-f!w4+g!wE3g!wEAi!wE?!sh%h!sy3h!syAj!sy<!x>MmQ2Hfk!x>9j!x>%j!x>`l!x>%j!x>@n!x>_o!x>Syfj!w03k!w0Am!w0=!sf%l!sfAn!sf:!wnMqQ2Hfo!wn9n!wn%n!wn`p!wn%n!wn@r!wn_s!wnUn!vuAq!vu:fV!#_dOqfpQ1wfoO1Q2<!s,%=!s,%>fo!#_d%g00SIS31Q1}fqg00TRS32!ti&!#}l%g00U`S33g00V?S34!s8$V^S35Q1nQ1wfp!#|~$v!s5/O7Q1\Q!s~,YNS36!s~'dQ33!s%$4O1O1S37Q!sr%2<!sr0!s5'!sr3ZZS38!sr-!se+=!se1=!se-g00[fS39!sj']7S3:!sj%!v[&1SQ2>!sX$6!sV%^CS3;!sV$!sH$!sD'4!sD%_RS3<!sA23!sA%a5S3=!wmMrfq!sg'<g00bQS3>!sK$!vk&!u~&!uF&!sQ'5!yz,!#5nNvQ2Hft!|~9s!|~%s!|~`u!|~%s!|~@w!|~_x!|~R!yO%sQ!{>3!z@'Q!{/+r!{/1r!z;3tQ!{&0!zu-s!zu1s!s`6!zp:!s`0=!s`09!s`&!zf7s!zf&Q!za%t!zF+s!za&Q3<!s<2!vp$!zWOuft!sb'<Q!zR-s!zR%!s,$!u$$!sL'!zR1!us+u!vU<t!vU1t!vU3u!vU<!s`0=!s`09!s`&!vU7t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'5!~#WzQ2Hfx!~#9w!~#%w!~#`y!~#%w!~#@{!~#_|!~#Xw!yd<v!yd1v!yd3x!yd<w!yd1w!yd3x!yd9w!yd1x!yN+w!yd-!s<1!ydTyfx!sb'!yd0w!yd%!s,$!u$$!sL'5!}97y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'5!|UU~Q2Hf|!|U9{!|U%{!|U`}!|U%{!|U?p+01@!|X^p+01A!|[X{!y-<z!y-1z!y-3|!y-9{!y-1|!xp+{!y--!s<1!y-T}f|!sb'!y-0{!y-%!s,$=!s,%!sL%5!{w0!u5$}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$=!s,%!sL%5!{;Rp+01CQ2H!y,$!{A8!z/$!{D$!s0&!{G]p+01B!{J$!sq'!{M@D!{MbE!{MS9!|n'!x_9~!x_0!vP$!xL'!uF'!xe&!sB8!xkS!vL$!w^&!sk+!xt/!w`'2<!s0+=!s0+!sX+5!{5-!u-'B!tj/A!u-1!sB4!u-WC!sp$!sk-!u-3A!u-+A!u-+A!u-+A!u-'!{-PG!{-&E!{-<D!{-+D!{-cF!{-+D!{-CH!{-bI!{-S!xU'D!x9/C!xU1E!sB/D!xUZF!w5&!sk+!xU3D!xU+D!xU+D!xU+D!xU+!te+F!te/E!teZG!sp$!sk-!te3E!te+E!te+E!te+E!te%!z:PK!z:&I!z:<H!z:+H!z:cJ!z:+H!z:CL!z:bM!z:S!vt$H!x4/G!x4ZJ!vn&>!u_,!x41H!x4+H!x4+H!x4+H!x4&!tGU!vx$J!sm&I!tG6I!tG+I!tG+I!tG+IO1O5!ySPO!yS&M!yS<L!yS+L!yScN!yS+L!ySCP!ySbQ!ySS!wnQM!u;$!w<&K!uC&g00cjS3?!sG$O1Q1\!sz&!s6+Q2xg00fUS3@!t1@!t#&LO1O8!vW$!si%!uh%y!wv%!sa$!sW$O2S3AQ1E!#ex3p+01O!#u6@!yt1M!yt+M!yt+M!yt+M!ytTS!yt&Q!yt<P!yt+P!ytcR!yt+P!ytCT!ytbU!ytO!sL%f0Q!y0%O!y02P!y0'Q!y'IO!y''Q!sd%!y'-PQ!xv=R!#{-B!t`,Q!t`RP!t`'R!sd%!t`-Q!t`>S!#w9>!zV1Q!zV+Q!zV+Q!zV+Q!zVTW!zV&U!zV<T!zV+T!zVcV!zV+T!zVCX!zVbY!zVW!xg,S!xgRS!xg'U!uT%!xg-T!xg>V!#|zB!tNKT!tN'V!tS$!tN/U!tN>W!#yE<!z51U!z5+U!z5+U!z5+U!z5T[!z5&Y!z5<X!z5+X!z5cZ!z5+X!z5C\!z5b]!#5eW!xULV!xU'X!x+$!xU/X!xU>Z!#~tA!wP%!sf=[!#~t:!y;1Y!y;+Y!y;+Y!y;+Y!y;T_!y;&]!y;<\!y;+\!y;c^!y;+\!y;C`!y;ba!y;Y!wm$[!wm>^!wmI\!wm+\!wm+\!wm+\O1O5g010H!v]C!%,^'ra!vj/,2HH!v^%1!$|o$E!sD$O2Q1]!sN&!%#y-kO1S3BO1S3CO2S3DO2S3EO2S3F!si-ap,1SO2S3G!$q0$p,1S!$q~3!$uV1OO1S3HO1S3I!$u733JO2S3KQ!t=%LO2S3M!t='hQ1a!#yq'O2S3N!tB%!#z,,gO2S3O!sd&PO2S3Q!t{/!#oV'!uj$!sa$6!sa-!s^$O2S3R!s[18!s[3!#fg'e!vN$!$Ze'2S3S!sm-T!sm0!$,~&!sm+!$-7-!s[,U!tJ1:!tJ3!s7&!w'1YO1S3VO1S3W!ve%X!sx-Y!sx/g0146S3Z!yF$!s~/!s8'!th$Wg00MYS3[!%&y$lfS3\Q2>!u^'!u`$]O1S3^g00nGS3_!sD/S3`O2S3aO2S3b!tU+c!tR/5BS3d!tR-h!tR$!s8'!#jZ$g00kGS3e!t%1fO2S3!xV$h!t%+iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3p!#RJ%FQ3p!#5BOd!#5B%b!#5B;a!#5B'a!#5Bbc!#5B'a!#5BBe!#5Baf!#Q4R!vX$1\Q3MQ3o!vaPh!va&f!va<e!va+e!vacg!va+e!vaCi!vabj!vaS!vX$1\Q3QQ3n!vaPl!va&j!va<i!va+i!vack!va+i!vaCm!vabn!vaS!vX$1\Q3RQ3m!vaO20!va&n!va<m!va+m!vaco!va+m!vaB21!vaa22!vaS!vX$1\Q3TQ3l!vaP4!va%22!va;21!va'21!vab23!va'!sq$!va@5!vab6!vaS!vX$1\Q3UQ3k!vaP8!va&6!va<5!va+5!vac7!va+5!vaC9!vab:!vaS!vX$1\Q3YQ3j!vaP<!va&:!va<9!va+9!vac;!va+9!vaC=!vab>!vaS!vX$1\Q3cQ3i!vaP@!va&>!va<=!va+=!vac?!va+=!vaCA!vabB!vaScQ3ig02[`p!#Mjc!%LB$F!#Gx%FQ1EO!%DM$];!t'i!sN'O2S3qQ1]!s6'Q2`O2S3r!t;$^Z!t;]A!t;'g02`7S3sQ3A!#P+9!#N~$tO1S3uO2S3vO2S3w!tP$aQ!tPUcQ2TQ1c!t'$yO1S3x!%CS9!s%'2BO1S3!sQ$zO1S3{O1S3|!#PY0}O2O2S3~Q2T!uT&S40!%$e$c4S41!#n]'3~O2S42!s-&!yw$41p,1Sg01o\S44O2S45!s=%!#P{146!s='!#PW-S47!s='!#P9&3SO2S48!s=&!#Oa/S49!sT'!#OC%g01\NS4!sB$;!s?$!#N\'3aO2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!sz$3Q4B!~xPH!~x&F!~x<E!~x+!%J9Z!wY%+02G!~x+!%J:E!s\$f0O8S4D!#3D8I!#3DaJ!#3DQ!v|%1\Q45Q4A!w,PL!w,&J!w,<I!w,+I!w,cK!w,+!%?c'!va;M!vab!%?iR!vX%1\Q46Q4@!vaPP!va&N!va<M!va+M!vacO!va+M!vaCQ!vab!%=JR!vX%1\Q47Q4?!vaPT!va&R!va<Q!va+Q!vacS!va+Q!vaCU!vab!%<DR!vX%1\Q48Q4>!vaPX!va&V!va<U!va+U!vacW!va+U!vaCY!vabZ!vaS!vX$1\Q49Q4=!vaP\!va&Z!va<Y!va+Y!vac[!va+Y!vaC]!vab^!vaS!vX$1\Q4;Q4<!vaP`!va&^!va<]!va+]!vac_!va+]!vaCa!vabb!vaS;Q4<!yj%!#?/A!u?$!%FK&dLS4E!vf$O!%F6%ejS4F!u;&!%/%$44!vK%!s=,!#D9/!sB46!sB>!#DC,!sB3!#DH-!s^4!#lj&4!sB&1n!s%$]!#DN+f1O2S4!#qC%f2!s5%HQ3bO2S4I!#pR$f2O2S4Jg02g>S4K!t,&ef4f3O4!w1%S4L!w:+000i284len'!wH$8i292P!s2%9!vL%hQS4M!u9,UQ1!w+&O2S4N!tz$g02ihS4O!w+,!u4-d!u40PQ1]Q4HQ3hO2S4QQ!tZ1!tR%!tL/kKS4R!wX5!#I>$R!vu5!s?0!#H$/3!#sk&gO2S4S!sK&a!#nW-g!zL'!zF,!s$3!}pPe!}p&c!}p<b!}p+b!}pcd!}p+b!}pCf!}pb!%4kR!}6%!ub$!{Z-c!}19c!}1>c!}1>c!}1>c!}1>c!}1;4GQ4IQ4JQ!|U+h!|U1T!zy>Q!|B+cQ2UQ!|7&Q!|2%c!|2/4PQ4QQ!ssBR!v85!{P-c!{i;c!{i3!{^+d!{^S!vQ/d!x$9d!x$>d!x$>d!x$>d!x$>d!x$Mi!x$1U!x$Hd!x$5d!x$6U!x$Ed!x$;d!x$;d!x$<e!x$P!#4^Oi!#4^%g!#4^;f!#4^'f!#4^bh!#4^'f!#4^Bj!#4^a!%<aR!yx+f!{O9g!{O>g!{O>g!{O>g!{O>g!{OMl!{O1V!{OHg!{O5g!{O6V!{OEg!{O;g!{O;g!{O<h!{OQ!vO/h!wg>h!wg>h!wg>h!wg>h!wgMm!wg1W!wgHh!wg5h!wg6W!wgEh!wg;h!wg;h!wg<i!wgN!#46Om!#46%k!#46;j!#46'j!#46bl!#46'j!#46Bn!#46ao!#46Zj!{6>k!{6>k!{6>k!{6>k!{6L30!{61X!{6Hk!{65k!{66X!{6Ek!{6;k!{6;k!{6<l!{6O!vM/l!wI>l!wI>l!wI>l!wIM1!wI1Y!wIHl!wI5l!wI6Y!wIEl!wI;l!wI;l!wI<m!wIL!#3WN31!#3W%o!#3W;n!#3W'n!#3Wa30!#3W'n!#3WA32!#3W`33!#3WZn!zp>o!zp>o!zp>o!zpM4!zp1Z!zpHo!zp5o!zp6Z!zpEo!zp;o!zp;o!zp;30!zpM!vK-30!w'=30!w'=30!w'M5!w'1[!w'G30!w'430!w'6[!w'D30!w':!uU2!s?0!w';1!w'J!~sP5!~s%33!~s;32!~s'32!~sc4!~s'!sq$!~s@6!~sb7!~sZ32!zR>3!zR>3!zRM8!zR1\!zRH3!zR53!zR6\!zRE3!zR;3!zR;3!zR<4!zRK!vI/4!ve>4!veM9!ve1]!veH4!ve54!ve6]!veE4!ve;4!ve;4!ve<5!veH!~7P9!~7&7!~7<6!~7+6!~7c8!~7+6!~7C:!~7b;!~7[6!z4>7!z4M<!z41^!z4H7!z457!z46^!z4E7!z4;7!z4;7!z4<8!z4I!vG/8!vGM=!vG1_!vGH8!vG58!vG6_!vGE8!vG;8!vG;8!vG<9!vGF!}SP=!}S&;!}S<:!}S+:!}Sc<!}S+:!}SC>!}Sb?!}S[:!ynM@!yn1`!ynH;!yn5;!yn6`!ynE;!yn;;!yn;;!yn<<!ynFg02lf!#4&&g02nGg02nb!s8'!}V$g030;!s831P!s\,32[Q2_g0348S4ag035Bg036LQ1<g0372O2O1Q2nQ4aO1O3!vD$g038F!sw%1g039f!s2&!td%fIO3!uZ%!yR+<g03;ES4b!%p?&!s%/7O1S4cO1S4dO1S4eO1S4fO1S4gO1S4hg03<\S4iO5!sv-Q4iQ!sA$>3S4j!%<:&!sF+=Q4bQ4hQ!s\1=!s\%Q4jO!$wXO3B!}I&@!}I<?!}I+?!}IcA!}I+?!}ICC!}IbD!}IR!tG+?!v~8@!v~-!w6%!&}25!uY$!v7%!s_+BQ1cQ2UQ1NQ2RO1S4kO2S4lQ4h!$Nt'5!sW;!$LC+CO1S4m!$L-%4nO2S4o!si$1S!seC!$vJ$S4pO1S4qO2S4rQ4h!$w832kO1S4sO1S4tO1S4uO2S4v!t':3xO2S4w!sn7!s%&OO1S4x!tH%y!s,%zO2S4{!t}=3WO1O2S4|!s}44t!sh%}O2S4~!sh>{!sh$50!sh-!vK$51!s[:2lO2S52!sV$N!&pR,!s%g3BO1!s$5S53!s=7!sK34!y+F11Q2OO1S55!s`+2S56!w\81Q!wT%!sL'7!vd>|O1S58O2S59!sr-!s8%:!vg;iO2S5;!vg'XO1S5<!u:>8O1S5=O2S5>!sZ$^!sR=2SO1S5?O2S5@!t^%g03?FS5AQ57!$Vz&^O2S5BO2S5C!$UwA!s%5!wXAS5D!s,%EO2S5F!}dGj!sb,GO2S5H!u,%Q5AQ5:Q!tu%IQ!sw%J!|q;XO2S5K!x;:12Q2fO1S5L!tw+2S5M!yKG!tk$S5N!s,%OO2S5P!#9f$?cS5QQ5Mg03@AS5R!''v&5!#3j=4!%$l$5T!~j;!tz%E!t<%U!t|/V!t|>;O1S5WO2S5XQ4hQ5QQ5VQ!t`-Y!wMG0!t</Z!vh;!to$4pO1S5[!sW+!sY$\!t3F!wG%S5]!s['^!#5k<!t-3_!t-=!sv$2S5`!#6a=1!u+$!sy1a!sy:4uO2S5b!~,/!xh$c!xH>yO1S5dO2S5e!s^-!zV%f!#;b-!}b/Q!tV%g!#7$-kO2S5h!&#`0!s$A!#@PO!%b]%3!%b];3!%b]'3!%b]Z!#@P'!%b]'3D!#@PB!%b]a3I!#@PZDQ!#?F>EQ!#>y:EQ!#>Y$!#>53EQ!#>&$!#=T3EQ!#=D$!#='3EQ!#<s$!#<g3EQ!#<\$!#;#3EQ!#:X$!#:83EQ!#9}$!#9q3EQ!#9f$!#9^3EQ!#9K9EQ!#98$!#7l3EQ!#7J$!#743EQ!#7%$!#6Y3EQ5P!s?$!vc5!#5b$!#553EQ!#4z%Y!s?5Z!s?$\!s?5^!s?$_!s?5!~w$!~M4EQ!~B%!~64EQ!}{%!}o1EQ!}_%!}SR!t#/F!yd<F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd8F!ydV!#87O!%lZ%3!%lZ;3!%lZ'3H!#87b!%lZ'3H!#87B!%lZa3M!#87ZH!}3<I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}3;I!}38I!}3W!s}/J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH8J!yHT!#7SO!%vZ%3!%vZ;3!%vZ'3L!#7Sb!%vZ'3L!#7SB!%vZa3Q!#7SZL!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o;M!|o8M!|oU!s{/N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,8N!y,R!#6tO!&#Z%3!&#Z;3!&#Z'3P!#6tb!&#Z'3P!#6tB!&#Za3U!#6tZP!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T;Q!|T8Q!|TS!sy/R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj8R!xjP!#6>O!&/B%3!&/B;3!&/B'3T!#6>b!&/B'3T!#6>B!&/Ba3Y!#6>ZT!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|9;U!|98U!|9Q!sw/V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO8V!xON!#5`O!&6m%3!&6m;3!&6m'3X!#5`b!&6m'3X!#5`B!&6ma3]!#5`ZX!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v;Y!{v8Y!{vO!su/Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x48Z!x4L!#5&O!&>\%3!&>\;3!&>\'3\!#5&b!&>\'3\!#5&B!&>\a3a!#5&Z\!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[;]!{[8]!{[M!ss/^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq8^!wqJ!#4LOc!#4L%a!#4L;`!#4L'`!#4Lbb!#4L'`!#4LBd!#4Lae!#4LZ`!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@;a!{@8a!{@K!sq/b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV8b!wVH!#3nOg!#3n%e!#3n;d!#3n'd!#3nbf!#3n'd!#3nBh!#3nai!#3nZd!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z};e!z}8e!z}I!so/f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;8f!w;F!#38Ok!#38%i!#38;h!#38'h!#38bj!#38'h!#38Bl!#38am!#38Zh!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb;i!zb8i!zbG!sm/j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx8j!vxD!~ZPo!~Z&m!~Z<l!~Z+l!~Zcn!~Z+l!~ZB40!~Za41!~Z[l!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG;m!zG8m!zGE!sk/n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v]8n!v]B!}|O43!}|%41!}|;40!}|'40!}|b42!}|'!sq$!}|@4!}|b5!}|Z40!z+:41!z+:41!z+:41!z+:41!z+:41!z+:41!z+:41!z+:41!z+:41!z+:41!z+741!z+C!si/2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB82!vB@!}FP7!}F&5!}F<4!}F+4!}Fc6!}F+4!}FC8!}Fb9!}F[4!yi;5!yi;5!yi;5!yi;5!yi;5!yi;5!yi;5!yi;5!yi;5!yi85!yiA!sg/6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#86!v#>!|hP;!|h&9!|h<8!|h+8!|hc:!|h+8!|hC<!|hb=!|h[8!yN;9!yN;9!yN;9!yN;9!yN;9!yN;9!yN;9!yN;9!yN89!yN?!se/:!ud;:!ud;:!ud;:!ud;:!ud;:!ud;:!ud;:!ud8:!ud<!|2P?!|2&=!|2<<!|2+<!|2c>!|2+<!|2C!'z~a4A!|2[<!y3;=!y3;=!y3;=!y3;=!y3;=!y3;=!y3;=!y38=!y3=!sc/>!uI;>!uI;>!uI;>!uI;>!uI;>!uI;>!uI8>!uI:!{TP!'{,%4!'{,;4!'{,'4@!{Tc!'{,'4@!{TC!'{,a4E!{T[@!xp;A!xp;A!xp;A!xp;A!xp;A!xp;A!xp8A!xp;!sa/B!u-;B!u-;B!u-;B!u-;B!u-;B!u-8B!u-8!zvP!%?>%4!%?>;4!%?>'4!%?>b4!%?>'4!%?>B4!%?>a4!%?>Z4D!xU;!%:`:4!%:`:4!%:`:4!%:`:4!%:`74!%:`8!s_0!%5g:4!%5g:4!%5g:4!%5g:4!%5g74!%5g6!z@P!%5G%4!%5G;4!%5G'4!%5Gb4!%5G'4!%5GB4!%5Ga4!%5GZ4H!x:;!%0n:4!%0n:4!%0n:4!%0n74!%0n6!s]0!%'v:4!%'v:4!%'v:4!%'v74!%'v4!ybP!%'V%4!%'V;4!%'V'4!%'Vb4!%'V'4!%'VB4!%'Va4!%'VZ4L!ww;!$~~:4!$~~:4!$~~74!$~~4!s[0!$z-:4!$z-:4!$z-74!$z-2!y+P!$yf%4!$yf;4!$yf'4!$yfb4!$yf'4!$yfB4!$yfa4!$yfZ4P!w\;!$u6:4!$u674!$u62!sY0!$p>:4!$p>74!$p>0!xNP!$ov%4!$ov;4!$ov'4!$ovb4!$ov'4!$ovB4!$ova4!$ovZ4T!wA;!$kF74!$kF0!sW0!$fN74!$fN-!wpP!$f-%4!$f-;4!$f-'4!$f-b4!$f-'4!$f-B4!$f-a4!$f-Z4X!v~8!$aV-g03@_!ub'g03B9!u{C!'DN3!v0%!'G5$O!,Fj%g03CTS5ip,1SQ!%nb$jQ1aO3g03D4!sp&3HWF!y#%1]!%ep&zO1S5kO1S5l!,LQ,2S5m!sK$!s8'!%n^85k!%fF&S5n!s,%oO1S5pO2S5qO2g03EI!tK;3O!,Hi-2Q1h!s5,!%p0%!%qW$rO2!sq$F^!sq8aQ3`!se%3`!%ph&tO2S5sO2S5tO2g01HcS5u!w/^Q34!+k\&g01JAS5vg01JlS5w!sA-!tT%1a!uU'O2S5xg01KDS5y!zb&5wQ2WQ1hg01LHS5zQ34!'lr$F>S5{Q1nQ1aO2S5|!+lt'!vJ'!sD&!t%,}O<g018IS5~Q3]O1S60!v/'^O2S61g03H2!y$,62Q!'tG%a!s7&3!s4'jO2S64!{V+000S65g018nS66!%tZ'67!uV'dO2S68!'OL&^!uo+5BO2S69!so1:!sN'!s\$;g019VS6<g01:2S6=!t,%f1O3pB0000i2:2Ha!|l$:S6>Q6;Q6<!tw'!t-$?!}O-:S6@Q!tr%3CO2S6AQ!tg+3C!tg+3DO2!td1B!t#&!tO%3C!tO,!tI'C!tI0!sh0!sF$D!tF&!z+$6E!tF,1t!v/,s!tF3F!tF01t!tF5G!ui1s!tF3H!uf'uO2S6I!uf-u!uf,v!tF3J!uf1u!tF5K!uf1v!tF3L!tF&!}L$6M!tF,2i!uf,r!tF3N!tF02i!tF5O!uf1r!tF3P!w-'lO2S6Q!w--l!}$,m!tF3R!w-1l!tF5S!tF0!sh0!sF$Tg03HcS6U!%{G'6V!ts':O2S6WQ6?!s7'I!tN3XQ6UQ57!s_&Y!sN'7O2S6Z!s_-C!s_3[Q2ng01;6S6\O1g004aS6]Q!s3%1<^S6^Q1n!s3$=<S6_!s3'@HS6`g01>>S6a!s;'>iS6bg01?HS6cQ6cg01?hS6dg01@lS6e!,sZ$B]S6f!#4&'6gg01LjS6hQ!s<&!#3z'6iO4g01CgS6jO7g01DjQ!t;&Q6!~=$kg01ELf0f2Q5{Q2]g01G8S6!x%$mQ1K!s9&Xf0f2O2Q6lO3dg01HD!tM%f1O3O4S6ni2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=Q5xf0i2>7__arith!s<$>i2?8__sat209!s8$?i2@!s8&10!s8$@i2A!s8'1!s8$Ai2B!s8'2!s8$Bi2C!s8'3!s8$Ci2D!s8'4!s8$Di2E!s8'5!s8$Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'8!s8$Hi2I!s8'!u&%Ii2J!s8&2!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N4cstr!s4$NO4Q5vQ5w!,#T+3Q4hO1S6o!|d&!#9n%1N!'\N$6pO2S6qQ!#:i3Q5z!#:K4}Q6oQ6p!#:T%!sb%rO<Q60Q61Q62Q65Q67Q6:Q6>Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ6VQ6XQ6YQ!|J$!|8$Q!|@&Q!|;&Q!|6&Q6`!zo,bQ!{z$Q6dQ!{p$Q6iQ!{[+!u%%sO4Q6jO7Q6kQ6n!vX$;!s+$<!s+$=Q6qf!w[%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$NO4O@g01MQS6tg01N^S6ug01O:S6!,+G$nO2S6wQ34g01OZQ3~!#@s$2sp!#@x0O6S6xg01Q3S6y!s`%Q1aQ1aO4S6zO4Q6uQ6!y-,6xQ6zO4S6{O2p+04ZQ!-<3,p+04_!&DK04`!&'F&zO2S6|Q4hQ5AQ4v!#5a%}!#GA-!sR+}O2S6~!sR&!&-q5!&8>+S70O2S71!su%72!#KzQ!'?I%4!'?I;4!'?I'4!'?Ib4!'?I'4!'?IB4!'?Ia4g!#KzZbQ!wj%!w_1cQ!wT%72O5g03IT!yf$!uk,!yl4p,2HLO8Q3N!y&$Q!-B3,!tm$!y;$g03K2S73!sA0h!yV%!uF%!uC%hQ2hO2Q1S!&98%!&1v&?O2S74!xh&5!&9D$76O1S77O3!sh3e!sh+72!sQ&8O1S79!,uOOp+04!$\z%4!$\z;4!$\z'4!$\zb4!$\z'4!$\zB4!$\za4!$\zR!x#2j!~W&Z!s<0k!x=5k!-,q%5<!-,a$7:!wa%!xH,3xO2S7;!xH&<O1S7=!sn=1NQ3VO1S7>!sv&?!sv%75O1S7@!s_72m!tA3!#3d-2jO1S7A!#3g&!tS$C!t[&DO1S7E!t[AHO1S7F!t[&G!t8+5c!sj&!sF$I!v7>=!sb&J!sb,f!sb&KO1S7L!{E2!tK-5!uk$M!sg&N!u]35dO2S7O!ss&PO1S7Q!--4&O!#`s%!t$/l!}1%!|_4l!|_%!|LV!$Zl%4!$Zl;4!$Zl'4!$Zlb4!$Zl'4!$ZlB5!$Zla5!$ZlO!sL%f0!|<3m!y'5n!xJ&6p!xB&R!{D&!zZ$S!sW=1NQ3yO1S7T!s_&U!s_&OO1S7V!s_@2CO1S7W!s_&X!y\&EO1S7Y!s_A!yi$Z!s_&[!s_&fO1S7\!s_@4xO1S7]!s_&^!ty&;O1S7_!t@A0O1S7!-=6%7a!s_&4O1S7b!s_@5LO1S7c!s_&d!s_&!uo$e!s_@11Q2f!~y%f!sd&g!u_&cO1S7h!|:2!sa+!-=u%7i!sT%2UO1S7j!}5/!}97oQ7:O2Q!#5X6oQ7?O2Q!#5:6o!#5:$!#4Y6oQ7GO2Q!#406oQ7JO2Q!#3g3oQ7NO2Q!#32?50!#32850!#32Z5!$[z%5!$[z;5!$[z'5!$[zb52!#32&5!$[zB5!$[za55!#32T!#38'!vx1!~l$!~d651Q!~N$!~F651Q!~0$!~$651Q!}j$!}b651Q!}L$!}D651Q!}-$!|~651Q!|h$!|`651Q!|E$!|=351Q!|/$!|#D52!uY=2!uY=2!uY=2!uY=2!uY=2!uY=2!uY:2!uY9!se33!~X<53!~X<53!~X<53!~X<53!~X953!~XG4!~X:4!~X\!$]4%5!$]4;5!$]4'5!$]4b5!$]4'5!$]4B5!$]4a59!~Xj4!{b=5!{b=5!{b=5!{b=5!{b=5!{b=5!{b:5!{bI6!u<=6!u<=6!u<=6!u<=6!u<=6!u<:6!u<7!sc37!}v=7!}v=7!}v=7!}v=7!}v:7!}vG8!}v:8!}v\!$^B%5!$^B;5!$^B'5!$^Bb5!$^B'5!$^BB5!$^Ba5=!}vj8!{E=9!{E=9!{E=9!{E=9!{E=9!{E:9!{EG:!tw=:!tw=:!tw=:!tw=:!tw::!tw5!sa3;!}<=;!}<=;!}<=;!}<=;!}<:;!}<G<!}<:<!}<\!$_L%5!$_L;5!$_L'5!$_Lb5!$_L'5!$_LB5!$_La5A!}<j<!{$==!{$==!{$==!{$==!{$:=!{$E>!tZ=>!tZ=>!tZ=>!tZ:>!tZ3!s_3?!|Z=?!|Z=?!|Z=?!|Z=?!|Z:?!|ZG@!|Z:@!|Z\!$`R%5!$`R;5!$`R'5!$`Rb5!$`R'5!$`RB5!$`Ra5E!|Zj@!zc=A!zc=A!zc=A!zc:A!zcCB!t==B!t==B!t=:B!t=1!s]3C!{x=C!{x=C!{x=C!{x=C!{x:C!{xGD!{x:D!{x\!$aT%5!$aT;5!$aT'5!$aTb5!$aT'5!$aTB5!$aTa5I!{xjD!zF=E!zF=E!zF:E!zFAF!sx=F!sx:F!sx/!s[3G!{>=G!{>=G!{>=G!{>=G!{>:G!{>GH!{>:H!{>\!$bR%5!$bR;5!$bR'5!$bRb5!$bR'5!$bRB5!$bRa5M!{>jH!z%=I!z%:I!z%?J!s[:J!s[,!sY3K!z\=K!z\=K!z\=K!z\=K!z\:K!z\GL!z\:L!z\\!$cL%5!$cL;5!$cL'5!$cLb5!$cL'5!$cLB5!$cLa5Q!z\jL!yd:M!yd=N!yd=N!yd=N!yd=N!yd=N!yd:N!ydGO!tw=O!tw=O!tw=O!tw=O!tw:O!tw5!sa3P!{[:P!{[\!$e{%5!$e{;5!$e{'5!$e{b5!$e{'5!$e{B5!$e{a5!,a?X!vr/Q!y%=R!y%=R!y%=R!y%=R!y%:R!y%ES!tZ=S!tZ=S!tZ=S!tZ:S!tZ3!s_3T!z[:T!z[\!$h0%5!$h0;5!$h0'5!$h0b5!$h0'5!$h0B5!$h0a5Y!z[dU!xd=V!xd=V!xd=V!xd:V!xdCW!t==W!t==W!t=:W!t=1!s]3X!yy:X!yy\!$j9%5!$j9;5!$j9'5!$j9b5!$j9'5!$j9B5!$j9a5]!yydY!xG=Z!xG=Z!xG:Z!xGA[!sx=[!sx:[!sx/!s[3\!y?:\!y?\!&IV%5!&IV;5!&IV'5!&IVb5!&IV'5!&IVB5!&IVa5a!y?d]!x&=^!x&:^!x&?_!s[:_!s[,!sY3`!x]:`!x]\!&Ag%5!&Ag;5!&Ag'5!&Agb5!&Ag'5!&AgB5!&Aga5e!x]da!we:b!we=c!we:c!we0!s[2d!s[:d!s[,!x@P!&:9%5!&:9;5!&:9'5!&:9b5!&:9'5!&:9B5!&:9a5!&:9R!vj/f!w&:g!w&-40Q!,<EY5!,Z^%5!,Z^;5!,Z^'5i!w9c!,Z^'5i!w9C!,Z^a5!,Z^R!,;y\6!,Z^%5!,Z^;5!,Z^'5m!vac!,Z^'5m!vaB6!,Z^a6!,Z^R!,;y\6!,Z^%6!,Z^;6!,Z^'61!vab6!,Z^'!sq$!va@!,Z^a6!,Z^R!,;y\6!,Z^%6!,Z^;6!,Z^'65!vac!,Z^'65!vaC!,Z^a6!,Z^R!,;y\6!,Z^%6!,Z^;6!,Z^'69!vac!,Z^'69!vaC!,Z^a6!,Z^R!,;y\6!,Z^%6!,Z^;6!,Z^'6=!vac!,Z^'6=!vaC!,Z^a6!,Z^R!,;y\6D!va&B!va<A!va+A!vacC!va+A!vaCE!vabF!vaS;Q4<g03LM!u/&!%:U7!-$r-7k!s@$!0+a/2Q5oO1S7lO1S7mO2S7nO2!v}%!vIRE!wc$!vS$!vG%!/pG2!0#i;3~O6S7o!t61Q2:!s|,!/plN!t_+F!sf$!-0q$6!-Yh'6!-Yh'6!-Yh'6D!/j#2!sE'!/dy9!sE+!/`W5!t$+!/q/3!{LOJ!{L&H!{L<G!{L+G!{LcI!{L+G!{LCK!{LbL!#IaR!y[1!y<:Gp+06F!y<XI!w+%!y<%G!y<+G!y<+G!y<+G!y<7G!y<AG!y<>GO!/wE_!u9+J!u>$!u9&!-[D'6!-[D'6!-[D'6H!u97H!u9AH!u9>HO!/w`\p+06N!{M&L!{M<K!{M+K!{McM!{M+K!{MCO!{MbP!{MR!x`R!t2$K!x`&J!x`+J!x`+J!x`+J!x`'31!uR&L!+P9,!/7,9!w5+!/70'!s8+!/+<,!ss&!/+y8!si3!s8-!si5!-|/8!si4=!si39!si,!+TV%!vQ&1S!uu&K!-tK26L!sI$!sE-!ya$3<!sB8!xS$!-_fH!y},!t`%!sk,!-dV1!{9$!v,+!uL,!sX-!%xZ3!}e/L!}eAL!}e>L!}ebR!}e&P!}e<O!}e+O!}ecQ!}e+O!}eCS!}ebT!#b1W!{$+N!|`IM!|`4M!{u6O!|`?N!|`4N!si9!|`=N!|`4N!|`6O!|`<N!|`4O!|D/N!|`1!sB4!|`WP!t`%!sk,!|`3N!|`+N!|`+N!|`+N!|`CO!|`AO!|`>O!|`5p+04d!to2P!to+P!to+P!to+PO!'Fs%!t$%!yJ/Q!wt%g!td/!y#/!sF&!u37!xc/!sM&q!sM2g00j3S7pQ!-H;$!sO&1Q3f!u|0cQ2WQ3[!s{$\!sO/O2O1S7qQ!-I}$!s<'S7rO2!,Z5%!%^7&!s9$1]Q3^Q7q!wR0!#4-N!$&+%6!$&+;6!$&+'6!$&+b6!$&+'6!$&+B6!$&+a6Y!#iwU!y>1S!y>BT!y>IT!y>9Q!y9/T!y9KT!y9,s!y9,!s<$S7t!y95t!y9,s!y9/g01^:S7u!uj3U!t{%n!#5O+W!#7/;f0!#6w/V!#5I$i2O1z!vv$Of7Q1gf1O6!st,V!#7}<1g!su0!tX$O7g03Mb!+kO-fU!uW/!s?'O2S7v!u`$OQ3v!#39%6U!,ipE6X!0$j$4E!yL$O!,_[/6Yp,!,R056Y!,E7<6Y!,8z<6Y!,,I<6Y!+zT<6Y!+pCK6^!+pC/7w!{g+!{m'!+pC56YQ!+pC2!v$'1!+pC,!ssBR!v853!s?/!+pC86Y!+pC:6Z!,h;}6^!#5N%\!#5N;[!#5N'[!#5Nb]!#5N'[!#5NB_!#5Na`!#^2RE!ub+!z/-\!{^9\!{^>\!{^>\!{^>\!{^>\!{^Ma!{^1x!{^H\!{^5\!{^6x!{^E\!{^;\!{^;\!{^<]!,h;]6]!x$9]!x$>]!x$>]!x$>]!x$>]!x$Mb!x$1y!x$H]!x$5]!x$6y!x$E]!x$;]!x$;]!x$<^!,h;{6b!#4^%`!#4^;_!#4^'_!#4^ba!#4^'_!#4^Bc!#4^ad!#4^R!yx'_!{O9!-#q=6!-#q=6!-#q=6!-#q=6`!{OM!-#=07z!{OH`!{O5`!{O6z!{OE!,~Q:6!,~Q:6`!{O<a!,h;[6a!wg>a!wg>a!wg>a!wg>a!wgMf!wg1{!wgHa!wg5a!wg6{!wgEa!wg;a!wg;a!wg<b!,h;y6f!#46%d!#46;c!#46'c!#46be!#46'c!#46Bg!#46ah!#46Z!-&_=6!,}]=6!,}]=6!,}]=6!,}]L6!,}]07|!{6H!,}]46!,}]5!ssBR!tx&!{69!,}]:6!,}];6!,}]Ng03O@!s[$!yw++06dp+06>O!%oL+6eQ71Q4dQ1b!u[&O5g03P^p+06f!sa/ep+06?!sa/fQ4vQ4!,r|+!s`$R:p+06g!s`/fp+06@!s`/gQ5:!tC$s!sF$!sa&SZp+06h!sa/gp+06A!sa/hQ7;Q4dg03U5!sH$!sc&V!|:$i!sc/hp+06B!sc/iQ7C!tF$o!sF$!sa&X3p+06j!sa/ip+06C!sa/jQ74!sa$!t6%O1O5Q!#V9$!ss%jO1!}A0l!t9%f0O5!#U_%1Q1rp+06]O6!sM,k!t`'rO5Q1c!wM&kO1!t7&k!#W2%p+06[f0!&:a&!sO'l!sO+l!#UV$}O2!#Y1$f0Q7}O3S7~eQ7~!&#[&UQ!%y+&8!&;0&71O2S81!&0^+72!#hZ&!|B&82!s_$!%s{%8!&;9&74O2S84!s_-5!s_3!&$o1!&%%$!&$u-!&$i-!&%%-UQ!%kv&86!t+'OO2S87!t=-P!t=38Q6U!%mL'89!&2~&fO2S8:!s_-K!s_3;!s_$!%ni%8!&6F'cO2S8=!s_-H!s_3>Q6U!%}n'8!sN'4vO2S8@!s_,6}!s_3A!&'QG6UQ!%q;&8B!tS'CO2S8C!td-!&=/28D!s_$!%sQ%8E!sN';O2S8F!s_-<!s_3Gp-0p-0!#5;%!s%+2_Q6\g01TPS8Hg01U<S8I!&GY$YUS8J!s1%Z>Q1n!,0|,8Kg01UeS8LQ1nQ4eO2S8MO3S8NQ!sd$Q!s?%37O2S8O!s:1!&D<&S8P!s9'!z+$QO3S8RO3S8SO3g01VNS8TO2!&-r&O3S8UQ!&89+;bS8V!s}$V!&7M$<@S8WQ1nf!st$Xf2!&/D&O4S8Yf1!sO%!s;'f3!s625Q!sd%5O2S8ZO4O4O4S8[Q!&99+=ZS8\!&0-8!&0E=g01B:S8]!w6$3O2S8^g01X@S8_g01DGS8`!u<$!sG%!vO$a!s4'1!w6+bO3!&0z%S8cQ2}Q6cO1Q!t]9g01RhS8d!tyTQ6gg01C@S8e!tP'jO2S8f!tI+gg01SLS8h!sk7f7O6S8iO7S8j!tqB!tUA!v0&^!&<O&dO2S8kO3Q8eg01W:S8l!sG$k!tt'2!vF+mO3S8n!t~+o!tV`6gQ8eQ8a!su+p!suC!w;X!u[%^O2S8q!t?$b!t?+rQ!w1:8O6S8sO7S8t!tb,d!uY\^!t@+u!waB^Q6hQ!w$+O7O8!s$'!&8S:i2P4__x1pB012Pi2Q4__x!#E@$Qi2R4__x3!s4$Ri2S4__x4!s4$Si2T4__x!#<Q$Ti2U4__p!sl%Ui2V4__p!sl%V!#508!#;q&1cf3f2O2O3S8vQ1!#jx%!~F%wf6O2S8x!s:$cf!1Fq$!/BI$f3O2O2S8y!sV&!sO$z!sf'^!s6%{f:O2S8|Q1\Q8wQ1hf5!sd&!sE$}O!#<^1!s+812P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf!#=l$Tp+07FO1Q1`O2Q3Lp,1S!#>p$!s<%!sF,!#qo&fJfIp+05Rp+07;p+07<p+07=O!wg%!&=1}i2W!&BD&!&D6$Wi2X!s8'!&D6$Xi2Y!s8'!&D6$Yi2Z!s8'!&D6$Zi2[!s8'!&D6$[i2\!s8'!&D6$\i2]!s8&3!&?Y$]i2^!s8'!&D6$^!s+$Ni2_8heq_str'!s8$_O!$FA'a!#qZ/lO1f0O3S8~O2Q1hQ8~Q!1I?%+06\Q1cf!1L3-9!#CI3m!#CI'm!sH%1!#CI'1Q91O3S92eQ92!#CI%80Q82Q83Q!#B;[86Q88Q89Q8;Q8<Q8>Q8?Q!#?wI8BQ8DQ8EQ!#>i:!#<m+Q!#;^+!#5`;!#:DBQ!#8sD!#7eD!#78E!#5vg!#:/'iO3S9!#<y&!saA93!#6%S!#5y$!#5q$!#5i$!#5a$!#5Y$!#5Q$!#5I>8vQ8xQ8yQ8zQ!#4C$!{:&cf5!zg/4!{5%94Q!#4Q|G!#4Q7G!#4Q'!$FC/fK!#4Q$S!#4L+p+07>!#4Q~!#4Q$!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#3I%!s+$!#3=;mO1Q90O3S95!w/&5!#3>%!sM0nO1f2O3!s7$!s=-oO1Q1cf3!ww,!sJ%!#QH,70!#QH$1K!#Hm%_S96Q5Qg03[=S97g03\JS98f2!#T5$71O1O3f1O2f0O2g03]6S99g03^US9:g03`5S9;g03a\S9!wE$1f!u1$aO2f2O2f2f1O3O!#==$Og03c?Q9:Q9;Q!sT%0f4!sT'!yv$=f1!tG&0!$%}$!u'+!#5w%!sB'O2!s8'o!s84!v1,!ue%cf4!v1/S9>!#Rn,9>O3S9?eS9@Q9?!si61O1f5O3S9A!s\+2Q9AO3S9BeS9CQ9B!#7d172!zj+2!|E%D!sa+6Q9DO3S9EeS9FQ9E!#7gT!&Ts9!#7glQ1!#OI/Q8H!#NE/4cO2S9GQ8RO3S9HQ!#N%$!sP8dO2S9I!s:'J!s+$KQ8PO3Q8QO3O3Q!#Nf0O3!#8v+!#N`+!#N7-W!wE$O2S9JO4S9K!#N[C!sZ'3O2S9L!#N[$!#9xC!#8=ViQ!#Lj+UO2S9M!#8:HMQ8e!#I@%7mO2S9N!#8E'!#JRY8g!#Ir:5O6S9OO7S9P!#M}`^Q8_g01AWS9Q!u<&6i!#Pw'!#;~B!#JIGg01W]S9R!s7$kQ10Q1:O1O3S9S!v?+S9T!#;]WU!#;H0!$bb-f1O2Q1]f1!wT$!#7N,!yX%Uf4O2S9V!~g+1p!#6n2\Q9UQ1hf3Q5s!#;i;!#;]6Uf0!#;9'!$c}+op+07LO1fyp+05Xp+07?O!#F\$!#:{~!#:{]i2`6heq_c!#Gt$`i2a!s6%!#Gr$aQ!#6h$!#68$!#5[Y!#FD~8GQ1n!&cw3!#3M$1O2S9W!#3GY!#S%H!#U+%tO2!#Sa&9XO7S9Y!|e+9Y!{XC!{='!1nP&tO2S9ZO2S9[!{7,!uB$\Q1hf1!sH&]!zl-12Pf0!#<^%LO1!#B3$!&iz$!z6~!z6_!s+$`!s+$aO9!#jv%cO6!$C|%96Q5QQ97Q98!#?K-O3f0O2Q1rO2Q99Q9=f1f0O3O3g03dW!#w_$7!%$?'71O1O2g03e9S9^!$D~&!sJ63g03e\S9_!sh9O2Q!sA+!-IS'!#>l$Q2]Q!t%23!sH+3O1!%6EP7:!#z4$78!#z43]Q1=f3Q1!1lN12Q!,yx7!1kt;9!&P@%9a!sq7!s%2!/v]&!,qt,!sv4b!sv&cn010!s#$20!&U:%!#{tY79!#{t&77!#{tA7;!#{t`7<!#{tO1!xV0!&Bh'74!#;1$dg03f9S9eg03fZS9fg03ghS9g!t{&6g03i4S9h!xP$g03j>S9i!uF$_Q1np,1S!s0%Q2U!s9'!/T=&!s=$!#F-$5O1!s6&!#z5'!s5$f6!sM's!sM0f5!s>'r!s/'T!sn1!uF%!s6-[!s6+nQ1nO!1i]3!s$'g03j[S9j!s0$khS9kg03m1S9lO4S9mO3S9ng03n;S9og03oIS9pg040WS9qg041eS9rQ33!s%f6oO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0O1S:1O1S:2O1S:3O1S:4O1S:5O1S:6O1S:7O1S:8O1S:9O1S::O1S:;g0433S:<Q!#LE$S:=!#fc$:>Q5E!tl$4O1Q:<Q1aO1O4S:?Q2_Q9fg044AS:@Q2qg045OS:A!sL'!sT/B!sT%Q9oQ:;Q70Q4dQ!vS/!tT%CO1S:DO1S:EO1S:FO4S:G!t6+6AS:Hg047OS:IQ9pQ9qQ:;Q:<Q5?!u&%J!u&&KQ5E!&[2%!-%3%:LO3S:MQ:IQ:;Q4uQ4zO3S:NO2S:O!tj-K!ud:P!sJ&!u?+:HQ:IQ9rQ!u'%QQ5GQ4}O3S:RQ!s}%S!s}-QQ4zQ4h!u'04u!u'%T!u'&UO4S:V!t,0:UQ5EQ!u2%W!s}&X!s}-U!t|:Y!t|3!tR&qQ4hQ:TO4S:Z!wW04u!tl$!wW$!wB%[O1S:\O4S:]!ss'!xR&8[S:^!u=$\!s+$FQ!{d5!se%_O1S:`O1S:aO1S:bO1S:cO1S:dO2S:eO2S:fQ!t3%g!t329MS:hg04:?S:ig04;MS:j!yo,\O2Q:jQ:f!s9$!#G0%1S:kO2S:lO2S:m!v-/n!t+/Q:hQ:\!sE/o!xB1pQ:f!wZ&p!wF,q!wF&r!vW-p!wF:s!yD:!xl-3x!xl%t!t8&u!t8,v!t8&w!t8-u!t8:x!yF1fQ!'<J$3S:y!sl&z!sl-!sE$!sl'9rQ!wh%{O4S:|!yI95G!y/$q!|}18!u2%}!u2&~!s;$EO1S;0O2S;1O4S;2!th1~!uV+;3!th%;4!t8-~!uV9;5!te:8!{0$}O4S;6!s@-;!s@$d!uR$`O1S;7O4S;8!xm1^!t/$lO1S;9Q!sH%:!sH2g04<[Q5WQ:i!yB&!$#4&1O2O2S;;!v+$eQ!z0$;<O4S;=!xZ7f!sH$!vF%;>!uz,?!uz&@!u3,;!#6h9;A!ydE7B!wX$;B!t8&C!t8,D!t8&E!t8-C!t8:F!yB1!$`a19rQ!~#$;GO4S;H!w`7;Q7B!wF'bO1S;IO4S;J!u74!w,%A!#3x&cO1S;KO1S;L!s9&!s4%MO1S;NO4S;OQ2nQ9fO1O3S;PO3S;QO3S;RO3S;SO3S;TO3S;UO3S;VO3S;WO3S;XO3S;YO3S;ZO3S;[O3S;\O3S;]O3S;^O3S;_O3S;`O3S;aO3S;bO3S;cO3S;dO3S;eO3S;fO3S;gO3S;hO3S;iO3S;jO3S;kO3S;lO3S;mO3S;nO3S;oO3S;pO3S;qO3S;rO3S;sO3S;tO3S;uO3S;vO3S;wO3S;xg04=iS;y!#B8&p,1SQ3JQ71p!'ve$!#aO35!#b:$9!#j>,;zO3S;{!#`|'5Q;{O3S;|eS;}Q;|!sl66O1f:O3S;~!s\+7Q;~O3S<0eS<1Q<!#r{277!#b='7!tD$<2!sa+;Q<2O3S<3eS<4Q<3!#r~~!#r~YQ!#Sc5!#SY^!#^&93O6S<5O7S<6!#\~+u!#[qGUS<7!#[h&\Q1uf!w'$8Q9\!#Z^3US<9!#ZU'p+05]O!'=l$!#S&~!#S&iS<:Q!zT%!y|%!yG~!yG]!'>wag!#YH+3JO2S<;O!'>wA!'Nf%JO2!'?#~!'?#,!x8h<!x8I!'Nn$NQ5NO1S<=O2S<>!'Nv+<=O!'Nv'iQ1d!s7$S<?!$=g1<@!'O%/<=!'O%3<A!'O%/!sh0!sF$B!$$4~!$$4J!#g'+!#`z3!#mY/!s632!s649J!$=L%<C!#4vAg01XgS<D!#5:O!#5784O6S<E!$:nI<;O3S<F!#n&+5EO2S<G!#n&+!tK:9O!t0A!sz%!#km-3tO1O3S<H!$$M+7!$:\}!#\[=!#\p:!s%O!'dn$!s$_S<IO2S<J!vF$Q!vF$f!w_&!u9%2TO2S<K!s:03xO2S<L!s4'}O2O3O3S<MO3S<!#s$&S<O!y3;6O6S<P!w?-!x3R5N!x3%Q!x3'!#psN!$,@%i2b4__p!#~:$b!}&2g01YKS<RQ1\f!0TL%f0!#7J%S!z\$O2Q1\f3Q1]Q<S!%#a%!#qF'<IQ1pf!0/3$O2S<T!$#\$!$<:%3JO2Q!#4f2!#q+3!$,Q%!s+$bf0Q3wQ1]Q3sp!0[3$<UQ3Gp,!'Gw$Sp+05;p+05C!#q3~!#q3Xi2c!$9e&!#kg$ci2d!s8'!#?u$d!s+$!#917V!#>C~!#>Ci!#DaA!#3DU8^!$6]0!#|o$0O2S<WO3S<X!|r+Y!|JBXQ6hQ<F!#6H+!#qPG]!$DN$0!tB&ZO2S<[Q1hQ<ZQ<S!#y-%12Pf0!zM$!#v9$!#q/~!#q/j:Q2?Q6]!2:-$<\Q<!0_|$KQ1?Q<\O1S<]g04?ES<^!#N%%7!'Ot$g04@KS<_Q!#iD$9Q!#i?U6!#i?:7Q!#i?-6!#iW4!#i?06!#i?16!#i?16!#i?DQ9jO3Q9kQ9lO4S<`Q:>O!'RM$!#Tu+O4g04AUS<aQ<\f!xw$bO!%BQ%g04B7S<cf0O1Q<_Q<`!#Ut'2O3S<dO2i2e2bs!yn$eO2eQ!#m,+Q9mQ:?O4eS<eQ9eQ9fQ9nQ:BQ;wQ5!0ky$nQ<_!sM$!s{'S<fQ<fO3!sn4B!sn$g!sn-GQ;vg04C4S<h!sQ+!$fp,!#Ry$!s0'f@g01]\S<i!wo,5!$9=,!x&,f0!$88&!#4B~!#4B~!#4B'!$/fD!$RZ+!#38@S<j!vI+f0!vA%1!s>$kf0!vZ&QO1!#3%~!#3%pQ5i!xt/!'~X$eQ5=Q2WQ4dO1S<lO2S<mO2S<nO2g04DHS<o!s[-<n!y765!$Sj+!sQ&!#dJ$<pQ1h!s8,Q<nO2S<q!#?2$!sC3!t]09O2S<rO2S<sO2S<t!tZ%kS<uQ<pQ<q!s+$tg04ETS<v!s4$pQ5{p-0Q<pO2O3Q5!'fG'h!x,$!xA$!'}E$!#A<$4F:S<wQ1hf1f0O2O1i2f1y!sM$f!sS%S<x!tn/!s0+!#[[%!u_,Q<nQ<sg04FXS<!tF+!s%/i!tR0!s19!}[%n!t,%g04G>S<z!t|+GaS<{Q1i!t|&4O2i2g1m!sc$gi2h1n!s1$hS<|!vf$d!tu'dO2S<}Q<mQ<rQ!tl9e!tlFe!tl/Q!tg'Q<{Q1e!tb,!t]%!tX'~Q5=!s%$!sZ$5=O2S=0Q<lQ29g04HES=1!#~C%!s%%2WQ2W!tO:2M!sm&2Wf0O1!t9&7S=2Q4dQ29!sD'9O2S=3O<S=4OBOBS=5O<O6!#4r~!#4r$6Q1dQ!zq$=6!#U/,r!#U/'<!+%/2=7!#T|0r!#T|3=8!#T|0!+%/2=9!$U<e!$D/2NQ9H!$Cf3!#TO19J!$CEC4Q8X!$C;H!#7W@bQ8_!#D\+8mO3S=:!#DQ&=;!$BH\!#Nc/!tiX`!to'kO3S=<Q6h!#O0/1kO1O3S==!$B;3!ty:u!#T[v!$h-%m!vQ+>Q8i!t[-!$Bg&!$WJ[!$WD=!$BH&cf0f1O2S=?O3S=@!$:g+4O2S=Af5O2S=B!|6$cf4!$eg%mO2Q9U!sR'^!sK%Cf9!#94$!$eP&!$C0=!#Q6<!$Ws-!$Wm5SO!$Wm$S=D!#h-%fW!sA/b!s0&fKp+05_p+07Gp+07Ip+07JO!vY%!#>M~!#>MVc!s+$!#QD%O!$eq$!#J^03O6O8Q2?Q!#JZ-<]Q!#JM2!#G:&;O2S=EQ70O2O1Q4dO4Q!#Gk+Q!#Gf0FO2O3!#7Z%!#GX6GO4eS=F!#Fh,OQ;ug04HjS=GQ74Q4vQ4{p!%@m$!s,&fx!#SG~!#SG~!#SGt5?O2S=HO3S=I!~I+J!soA=I!#SG`!tB%KO2S=LQ1hQ=K!#SG~!#SG~B212aS=!17q$!%P<$74O2S=NQ1hQ74!/-C'!s;$OO2O2e!z<~!z<~!z<0!y}U4uO2S=PO3S=!#c#&S=R!yNF!yK+!sh%SO2S=T!y>~!y>~!y8'4vO2S=UeS=V!xx~!xx~!xxL!xr2zO2S=WO3S=XQ8e!#3G+!xuG!xs&zO2Q<S!#30~!#30~Q1]Q4{Q=OO2eS=YO<Q<R!uR%!#Zy&KO2S=ZQ:LO2!s<-;O2S=[!{i&\!#jU&Q=[!vr&!s4%Z!#kK%!#;m5OO4eS=^!#;m,PQ;tQ!$/b54!$/b$<:Q<<Q<VQ=M!#aV$!#=rIK!#^p5!#=t$<d!#=]=P!tn$_!#^70sQ!#]Y/SQ;r!|>~!|>j!#zAB9Jf1!%8{,=`!#LTB!#yp9!}/F!#ti%^Q<MO3S=a!s-&b!#IN/!}xHmQ<;O3Q8eQ=a!#>3+!#K;u!#vr$!t3+Q<E!t6-!v$gKO3S=c!#4?&}O2O3S=d!#:O,mQ=PO3!v;Q=W!v;%!s7%!t,+5G!t,%e!vQ+!#w:Q!ya+!#3+'1pf0!0~M$=f!s-&g!$i6%!%,8$3JO2S=hQ=f!#vy31!#vy%f3O2!sx02!#zn$=i!v/$!$yF$4u!sf%]!s5&z!#4>$=i!uL%2!#wOBf0Q3wp,1!+0m'2dp+05AO!%1@$!#7R~!#7Rj!#7A2QO2S=j!vB%!#7'&!#6x%j!v4+!#503SO4eS=k!#4v,VQ;qQ!#kL,!+Cz&Q6}p+02DQ!#k<$6}Q!#Ri&Q6}!#k-+S=l!#]I%6}O2S=mQ5i!sS$!#el1hO1S=nO2S=oO2S=pO2S=qQ<oQ6}Q=pg04JHS=rQ4v!#_F%s!1Zx&nQ5=Q1aO3S=tO1S=u!s<&4v!yF$!t/$!+Jd%!s_$vO2Q5i!s6,w!$^K+S=xg04JiS=y!sF,z!#]n%!s4%{!#g$+=w!#^2$=w!sB$!yy'S=|g04KPS=}!sk,~Q1h!tv&2S>0!sk$!s7$!sk%]Q=w!sB$!sk+>1g04L7S>2!sk+>3Q=t!uS&=v!ui$!sS'4g04L]S>5!sS,6!sS-wQ4v!sS,7!sd$!s=$1nQ=rp,!+ff&>8Q!v]'!s;$!v^-!sK-9O2Q5j!vT->:Q=y!sG-;Q!vE%64!u[$j!v=1><Q=}!sT-=Q!v-/5j!v-%!+nC$!s\->Q>2!s\-?!uU,>9!v&0@Q>5!sO-A!sO,5jp,1S!sP,B!sa$n!t:$n!$Fw5C!$Ge$G!%&y/>CO!$FI&CQ>CO3S>DeS>EQ>D!si6DO1fHO3S>F!s\+EQ>FO3S>GeS>HQ>G!$Gb2E!$Gb'EO1O2S>I!sa+IQ>IO3S>JeS>KQ>J!#nO-f;O2S>LQ1hf;Q!|M$>MO2S>NQ1\Q!s>'!}'/!v=%OO2S>PO2S>QO2S>RQ<uQ>LQ>M!s+$QQ<v!s/$L!#n3%>L!#n3A<xf;f;!uJ%f;O2Q=pQ>PQ!#mD^!#lW'<}Q=oQ>O!#lL_!#ks'=0Q=n!s/$!#kcL=!-PN$=Q=0O<OBOBS>SO<O6S>T!%\Y&!%[,F!#C%:6Q1dQ!wY%U!#jz+>OO!#jz&>!%[B2>V!#jz/>O!#jz3>W!#jz/!sh0!sF$X!$5N'!%JJ9!%XW'4MCS>Y!%/S3LQ1nQ9tO2S>ZO3S>[!%01/6oO2S>\!%0E0hO2S>]!sj34fO2S>^O3S>_!$$q$S>`!#kx'g01YeS>a!s1%ZNS>bQ!#p|&>cQ8QO3S>d!t609uO2S>e!tJ1gO2S>f!s:'OQ!sx$Q>cQ8PO3S>gO3S>h!$&@%8TO2O2S>iQ!%2]79sO2S>j!v03>]O3S>k!s=&9IQ>dO3S>l!sy+S>m!sw3!v@,!sl+fO3S>nQ!s^0o!s^&!wM5>jO3S>p!su']!s/'fQ8N!vk'q!t>-!vH'>Z!s/'^Q!un4r!t='r!t~<>n!sf,!ug&G!ug&s!st-!sf4!vT'!vF+>fQ!sX7>i!%]|,>tO!$/%/S>u!%6N7!s+/9Lf6!#L0+f6!sI1!~H$6O2S>v!sM/S>w!s5/!s^$!sj,!%7c86!s65X!sa&!tj6Z!td2!s2/!$H|'>x!$VtC!$I;94MoS>y!#KGT!#J%%!|c$zQ8_Q6g!#J,&6S>{!$C4H!%8s%9O2S>|!#u-,lQ1nQ>z!sF&3zO2O3!%`^,Y!#;6$}!#L>'O8S>~!#NvC!#u%U!$S|$>z!#t`3!%Lu\!u<$7AO2S?0!#ah&?!vFB?0!tU0!ug$?2!ugZ!wcL!wR$>|Q=PO3S?3!wf7^O3Q?0O3S?4!wQ+!teC!#RM\<N!#UA$?5Q8eQ>|!#R+M>|!$PG$?6Q8eQ!$K>'O7S?!#{;`>}!{c0S?!uv[!yi]!v#+S?9!y^B!ut%!$S2&S?:!$S5<8s!srH!$Rz&S?;O7S?<O7S?=!uyq!$P#99O6S?>!tsB5!ug2?!ug>!t59:O6S?@!t5H!v&,A!yq%B!#\:Y!$Rl<;O6S?CO7S?D!t&Z?9!t&;<O6S?EO7S?F!#5?B!%=VH!$+'+<O3S?!$ZA+S?H!$&C+!$&K<S?!#X\$!%ZrAi2i4__x6!s4$i!s+$!$&b&B012bi2j4__p!%j1$ji2k4__p!%j1$k!#FRD=tg01o?S?J!#Gq%?K!#M|%3!#RV'f6O2f4!#RH,?L!#R9%8zQ1hf6!#R80?MQ!sk'!%\E$4u!#\u$!ss%3O2f7O2S?N!sv'!#]m/4!#^_$?O!s-&P!$V/,5!$V/$?OO2O2S?Q!tx&7!#XF$?R!so$!#Oo&!t2$S!s`&7!#_I$?T!$WX,;Q1]Q?T!$WX'S?U!sg%f=!t],7!tU&V!s-&W!sg->!sg$W!sg-X!#`I/8!$XD&?Yf@O2S?Z!tl,:O2fBO2S?!%C-,9O2S?\Q1hf9!#QY%5WO2S?]O!$-rF!$/2T!#w7$i!$/>-!s+$b!s+$!43F$kS?^f0Q3L!$Yl'Q4!uI$_!#M`%!s4%`Q<UfBfHfA!#at'fIfGfMfNp+02gp+02kp+05<p+05@p+05Dp+05`ODS?a!{m$!#b;p!$-r7i2l2r!$mC$li2m2q!s2%mi2n2H!%mM$ni2o2H!$\$$oi2p2H!%n1$pi2q2H!#d5$qi2r2H!t-%!,2'$4i2s1q!s1$si2t2H!$Zk$ti2u2H!$[1$ui2v2H!#uJ$vi2w2H!tK%wi2x1!u6%x!$0bSQO2S?bQ4z!$0b$h!$0b>UO2S?c!$0e-S?d!#d#3VO4S?e!$QB-XQ;pQ=GQ4v!$0c~!$0c~!$0cX=R!#8S@=Q!$/uV=TQ1hQ=S!$/a~!$/a~!$/a$?f!uB$UQ1hQ4vQ!$/I+=VQ!#{g7!z;$g!#{g$!#kL0?g!#{F<XO4eS?h!zK-YQ;o!#{F54v!#{F1?f!#{FH?c!#{>VY!tf$i!#{>0n!#{>0ZQ;m!#mF-!/l6&!tz%3Z!#mF%4!#dT$!#kq%!$YN~!$YN~!$YNR=QQ8_Q!$2r'!|HF!#l0$SQ=S!$YM&!$+t~!$+tw!#p|$=pO2Q<o!s1%!$Xk;8@!|i'pO2S?jO2!s<0>PO2S?kO2Q<uQ8@Q?j!s+$kQ<vQ8@Q8@!#hv%8@!#hvC!#7~%!#kD$4v!#hy'!#fP$!z3~!z3A>UQ>VQ>WQ>X!#7}Z!#JVO!#IiB!$|,5BO1O3S?l!#M,'mO7S?n!#Y<e!$;s+?o!#9{F!#KB,!%agM!$wU$DO2S?!y{$q!#E`'!$#{$4uO2S?rO2S?sQ1hQ?rQ!#Ea1!}<+p+05_O2S?!,Ot$!$L;~!$L;~!$L;E?bQ4q!#BLET!$L0AZO4eS?u!#9#,]Q;l!#9#/!&R|/!s/+f?!#90%!&Uo+!#5u&!sI+!#9<~!#9<r<jQ<kf!111+!#7w~!#7wt!wK+!#7}&!s7-!#8';7vQ1h!sa1S?v!#81$!sB2!#87$w!#87$7vQ?v!s+$wQ<!s/$7v!#87%7v!#87D!ya4!#8C%!w@+!#8I~!#8Ip!#wOF!#ps,!#qR68SO3S?xO3!$cCB!s+/>wf4!#na,2!#os6Zf3!#pO,?yO4S?z!$c[`a!#hk,b!$c[$?{!#8q'|!#^iY!#d1B!$I>'!&Lz24O2S?}O3S?~!$;H$!%8Q,S@0!$>`v!#nh$!&Jc+@1Q?>!$?s[?9Q?@!$fMhaQ!&PE%Q?~!tk+2!t$`!#pX%!&Na'@3!u]Z=>Q?C!u]-!#bu2!$f>W!&>b$!#bf5!s+$jS@4!}SB!#b<&4HO3S@5Q1\f7!#`4%!2hQ%f5O2S@6O2!#_@%S@!2?f$J!$fL&!#^m$8O2S@8f;!#aU'7!&Mr-!sD$9O2Q?S!sY'^f7O2f?!sj%?SQ1hf7Q!#_DU!#_8[S@:f0Q=DQ3LQ3PQ7v!$8m$!&@1'W!$gS+!$gg,!#=m'Kflp+05[!$gm'Hp!$gm+!#;e$!#BX~!#BX~!#BXE=E!$Eu$!#BXB\!#BXA]O4eS@;!#BX,gQ;k!$Pq~!$Pqk!$w2<S!#:b1S@<!$+@C8X!#:k/!s2-S@=!#:z19LO4S@>!#MsY?9Q<PO7S@?!#5of!$tJ'@@!#;@ZrQ8iO7S@A!sg+!#rNB!$cb-!$Oh'8bO3S@BO3S@C!tc+DO!$usv9!,{@%f2O2S@E!#5%+4!#p]$Q1]f3!$Nt$1cf4!#6A$FO2S@G!#549!$u:OQ!$u:&@H!&9q'!s?,!%4I&!#4Y'p+05]p!$u?&HO!&Y7$!$`9~!$`9m!#c9%\O2S@I!s4'fO2S@J!#3U5gO4eS@K!#3U,nQ;jQ<iQ2]Q6lQ2]!$Mx,QQ2]Q1nf0!%lV'1a!&-{0S@L!sJ%g04NSS@MQ!2~P/c!%<2+!%@P+O2S@NO2S@O!%hp,@P!t2<O2Q1aO3O1i2y1!#=N$y!u#&2q!u#3!sk'@L!s]+!sX&!#60:!-'6%=O2S@QQ6WQ!-4U+A!s@,R!$Ba1@S!-'6&!sE$TQ6Z!s_17!#y\/!s\'U!&u<&!s\$VQ8C!s\0!s@&!s\3W!&u9&!s\$XQ8F!s\1;!s\8Y!&{H&!s\$ZQ81!s\11!s\8[!&{E&!s\$\Q84!s\14!s\8]!#9WM!&{6%!t-$^Q87!t-1O!t-8_!&{3&!s\$`Q8:!w41f!s\8a!&{0&!s\$bQ8=!s\1c!s\8c!&{,&!s\$dQ8@!s\,=!-5>2@e!#;_;!%gHB!$=?Wi!$=41!%gV<!$$_$!|b+O3Q!$%k&f!%gg~!%ggP!#5&6!~,71a!~,+eQ!#3l:5!#3l'5!#3Z$fO2S@g!#3l-hg04O0S@iQ1KQ2]Q@hQ2qO!xL%!#3@&O!xQ'!s<0gO2!sZ'P!sZ$!sJ%g04OKQ!t3/!#3o;@QQ@SQ@TQ@UQ@VQ@WQ@XQ@YQ@ZQ@[Q@\Q!|TP@^Q@_Q@`Q@aQ@bQ@cQ@dQ!zL=!#Bm?!#Vc$IQ8S!#V\3S@j!{#+!#B/D@1!#@qB!#B2D!#A]D!#A>J!&Wb$!#@z'O!%7nyh!5;/&@kQ=B!%7<%=C!#O9$l!y[/!%7f$cf5f6O2S@mO2S@n!#O4?!#A+OOO!&h/1!s<,b!s0'!#A%,2\!#N]&7Ep+07FO:!v#$!~v~!~v_O4O6!~z82]Q1nQ@h!#@3=o!#3D1!'g,/@pQ!~n,pQ6lO3S@qQ3N!~d&3NQ@q!~L,k!se1!~M~!~MaQ!#svn@1Q<5O7S@r!}1+@1!&$CH!|>'\Q@kf!w6$s!|B&1O2!{O4Uf0Q3P!#Hh/WO!&$I~!&$IP!zVG!zN&p!zN<Q!zN02!%^61mO2Q<f!sB%!#I31nO4eS@t!#I3,oQ;i!%#U~!%#Uo!zLU!z,-!#AdV!%]f$!#Ad,!zpP@s!#a3%!#Au1!zrGYO3S@u!t%$!#PU~!#PUj!zB+@I!z:;o!z:$v!z:-rQ;hQ=GQ@g!$;p$!#Bp,g!$;u&t!#]?~!#]?{!#AV7!'Bh'9G!&rD/@<O3S@w!{<+!#pLa?}Q8_Q@B!#Z?'x!#mL\8sO7S@y!#mOe?}!%Tv$@zQ8e!#pp,aO3S@!#r:'@|!#Ccd!#^B<?>O7S@}!sg,!#:I9D!uGA@CQ6h!#^\+@{O3S@~!$,h,!#n-s!#mq@4Q1cf1f2O2SA0O3SA1Q1\Q8zf7O2SA!#mC&6!%c1$A3Q@6O2SA4Q=A!sN${f;O2SA!+4$$]f5!$PG$1cf6f7O!s{$!sV$7Q1hQA6!sD%@9O2SA8!#m`G!#mTOf0Q!#_X'fU!-l=-!#_d=!'-g$]p+07Fp!#_k+=SA!#_n~!#_noSA:!#ci%!#5Z'!#P?$hQ@gQ3!$D^CpO2SA;!$D^6A;!$D^<rO4eSA<!#79,sQ;g!$D^,!#78-Q@gfB!#>i~!#>i~!#>iP!&G5KA=!#>%+!&G'7A>Q!#=\~!#=\pSA?!#<\~!#<\u!$-w2a!s+$b!sD$dO2SA@Q8OO!'/{$!$-t:!&@%C!$'GX!$ug$lO2Q!'O4-!%C10!t>:!',[,!$+SF!#<:'^!$uX,!&:4T!#9\0\Q1]Q5lf0!'9e$Q1\Q@E!'9J$!&G-$eQ1d!#9j$A!#8S3!#8A0!#8%+3LQ5q!#~B0!$^+&5]O!$\#$!|6~!|6m!#5^H<>Q<@Q<AQ!&IM~!&IMI!|?'!#5m1!%MoD!{c:!&H/K8nO3SAC!$5M1!{GI!s]&!&BJ+!%J4V!&A~/!zu%!'#N$!$0;$!sA&1QAA!&AR2!{,2f0Q7v!#?y,!#?e'l!$'o%!$,c~!$,cc!s+$!{,2DQA:!%W^Op!%W^XsO4eSAE!$[F0f!$[F0wQ;eQ=GQ7;Q!%nJ~!%nJ~!%nJ~!%TF$LO3SA!$dp&SAG!|MBF!%n?`3xO2SAHO2SAIQ1hQAH!$e\~!$e\~!$e\$AJ!uV%!yj$7;O2SAKQ1hQ7;!$ehEuO2SAL!#H07L!#H0<w!{`$M!{N-xQ;d!%b06;!$eh1AJ!}PPu!}PYx!tn$N!tn-zQ;c!$S8%@gQ!%YL-@O!$>n$4v!ut%4{f0!x|%012OQ!/9fa!&qv%37!$Om8!-~6-7O!-~-0dO2SAO!-}~K37!%IL$!-}s'!#3H~!#3HP!#~0B!#t\B6hQ8k!#EA&!#}o:AOf!&f?~!&f?]!$A#6!x}=7Q!/+$'d!/%4$AP!xs:!x`&!/'i%!/'^,!xi~!xi~!xi48kQ6hQ!/+'DAP!xi~!xitO@Q6tQ6{!/'f&7!/'a&!']$76!#{f$:!$&#+O3SAQO!'[g+AQO3SAReQAR!sf67O1f;O3SAS!sY+8QASO3SATeQAT!%Y#28!#]+'!&Gt$AU!s^+<QAUO3SAVeQAV!#SG~!#SG\!#b/9!#SY4f!#i',!#i=$O!#i4%SAW!%M|:k!sd4I!%RF$AXO!']4K!s+0WQ1n!#cW$Yf7!$HT8f2Q>vO4f1Q?yO!&@eC!#j5D!%E0\8a!%rh'!&R&,!#MEH!#T|&9MO3SAZ!sl&!%sV~!%sV&!%r]$>|Q<M!%r9+!$[|]8p!$[|d!#mE$AZ!t]'!#m4~C!%vCg@C!#oO$A[!#I1,a!%v,Sa!%v,'!$3E+7!$\}li2z4__x7!s4$z!#[M/B!&nS5!s%3A1!#DE'f4!%>%$A\!%v`/8}!%@R%!$\'$Y!&DG'z!$\o,8!$\o-9O2SA]O2SA^Q!+'\-8!$\r%!%@C+cf7!sd$f9!#n^$_!sm&cf:!%w80:!%w8$A_O!$]Ixz!#]v-!s+$b!$5e-R!$5e+Q3w!#Fq$!$]S+V!$5y,R!#o>'R!#o>/fLp+05Bp+05^p!#o@'p+07I!$]W~!$]W]!#N65i2{2A!/L4${Q1cQ@g!%t>$A`g04PKSAaQ@gO1SAbO6!#K4,J!xD%!#N&0@J!%qV%!#L:5zO4eSAc!#L:,|Q;b!#L:/!#Mf=8Q!4f,%!#MU1!$^q-f8!$^h-!#Lf$g04PlSAd!#pA7!':t1O2SAeQ1pQ@g!$8N-AfQ@gf6fO!$$z~!$$z~1nQ!$$NO!#<jD!$#ZD!#~if!#~JD!#kFB!#;}'@CQ8^O3SAg!#84GAgQ6hQ!$%/'!#~t~!#~t3A1QA2Q!#~?$!#~5&Q1aQ1pQA6f5O2SAh!#Mn$AhQ@9O!#}{sQ!#}-~!#}-rip+06dQAfQAi!$BK=!#bd~!#bdS!s%%!#P`2!#Gp$9J!$hm&Aj!#PkH@C!&`r/Ag!#@X,!ziK!z?-!$Um$cf0QA0O2SAk!#k`%pQAk!#\?$!%?X&!yh/f0!$+1?O3SAl!tK$!yk~!ykkg04R=SAm!}F'eQAef9QAf!#Pq&n!|f%QAeO2SAn!$&S~!$&So!s%/!$:[2!%|b'OO3SAo!#}%6SAp!#OoDZf5!$q/,Aq!%,7=!{L%r!%+z`^!%+z0aO3SA!#Y^&SAt!#K6Y?9!$p`$Au!#u`H!tU%!&B?%!$p]&AsO3SAvQ8m!#~7X!+?q6!#9$5K!$kH%cf2f3!#YL$wQ8x!s?&2Q1pQ@G!s@%!#8dQ!+&w-!$7F>U!$7H%O8SAx!uC$!~D~!~DkO8O=QA`QAbO6!#l7MfO2SAy!#Fd$!#Ec?!sW'{!$}VA|O4eSAz!#v{0a!#v{/;2Q;`!%AB-!0m=&Q5Jp+032!#Gk%5J!y#+Q5J!&Ac,A{!&y;&JO2SA|Q5iQ5J!%<X$A}Q<o!s4%Q=r!$o7'A~!&=K'Q5:Q!&=J'@R!&@w$!sN'B0!%j#,B1Q=y!sA,2Q!&@g-B0!#@D$B0!$jt/SB3Q=}!s[,4!&=O/!s[%]QB0!&=O0B5Q>2!s[,!&?},@R!&=N-B7Q>5!sN,8!sN,B0Q5:!sN,9!s_$!s=$1nQ>8Q>:Q>;Q><Q>=Q>>Q>?Q>@Q>AQ!&=v1!&=9$!&<a$!&<+3Q1cf!$=6$SB:O2SB;!uw$:!w@%B<O2SB=Q1\Q!s?+>PO2SB>O2SB?Q<uQB;QB<!s+$>Q<v!s/$;!%@r%B;!%@rDB:QB:!xj&B:!%@`1SB@!$u9&!$qLF!#9i9!%@,,!#W<'!#FZ;!&0g,!&-CD!&'kD!&%L~!&%L0!$8>%8O2SBAO3SBBQ8_Q!&%>M!&#_D!&#2D!%|YD!%yzD!%y@D!%x^D!#N4E!$%J+GO3SB!%+}'B!$N;ABC!%To3!s$3!#<-4SB!#9<$!%=@_!s+$!%xpE?LQ!%wx358O2Q!%wg,?QQ?RQ?UQ?XQ?ZQ!%u',Q1cf9!~p&F!#5f%FQ!%u%~!%u%EBGQ!%s{~!%s{0!s+$!#J&$m!s+$!x9%o!s+$!#\u$!%s@$!%sQ%!s+$s!s+$!%YD$!$H>$v!s+$w!s+$x!%WVO5G!%;|D;1!#=L0SBH!#=O2;2O4SBI!%ry,;4Q;_Q=GQ5:!$5:~!$5:~!$5:~!$5:$!#6<$J!~n+K!~nBJ!&|Sa8O2SBLO2SBM!|{$L!$5:~!$5:~!$5:$BN!$5:,5:!#3H$5:!$57E~O2SBO!$576BO!$57;;4O4eSBP!{K-5Q;^!$5755:!$571BN!$57O~!$57W;5!tn$Q!#Gd0]!#Gd06Q;\!#Gd/!1c/%!u&%3B!#Gd&:Q!#Gd+:!%t%~!%t%~!%t%RBJQ8_Q!}G+!|mF!#Gd$LQBL!%t%~!%t%~!#L-%!%c&&!s1$!$4681\Q6W!|q'pO2SBR!#u~$!s<+!#I#$S!%bp$6WQBR!s+$SQ<vQ6WQ6W!#H|%6W!#H|D!zQ$!#Nh&:!%t%~!%t%~!%t%K!%rzg!zx-!#9>D!%rwQ!%ra3!#9D$TO2SBUQ1hQBT!%ra5Q!%rT~!%rT~!%rTO58!%VzE}!#XJ@;6O4eSBV!#7R,8Q;[!#7R/!,Ep+!%<m$!s0'f>!#7]%!sB-!#i4'!'cs&!%rX~!%rX{!u4%!']p~!']px!wN+<n!#6V$!s8/!#6];!|l&!sQ$!$<W$BWQ1h!s8,!']M$BX!#6v$!sC4sO2SBY!#6}$BWQBX!s+$YQ<v!s/$!#6}&B!#6}E!s|,!s0,!#l`%!tm,!'\[$Q!'W~~!'W~,=6Q=7Q=8Q!'VjT!#7:X!+d\-T!#5zF!+dG$!+d=&!'Ov1!+d:-S!+d:$EO!+d:~!+d:\!%epp!#5t&!'NT>;7!#5tA8O4eSBZ!#5t,:Q;Z!$wI~!$wI~!$wIE!$hZ:5Q9XO7SB[!#qCL!+1e&1l!+l}'!%?4Qf1Q9ZO2SB\!+u,$1lO!%?48!#4p-!-6@%!s2'p+07CO!+@g~!+@goQ!%`|';7O2!s1'9!#P#7:!z[$]!z[-=Q;Y!#=&&pQ1pQ?]!%Rx,B^!$5i-B_!sM$!$8B$N!sM,f0!$6v&!{M<!%Fu~!%Fu,6!&V-'B`!&{{+5WO!$ux&?]!#`@0SBa!&{{/5W!&{{3Bb!&{{/!sh0!sF$c!|y;!#bl;!#}]:9IO3SBd!'gs6SBe!$7rM!|xAaQ8_Q!'g7'!#|[Y!&&WIbQ!&&>5!#}v\?>O7SBf!sgC!&$K,!tsF=:Q6i!ts%!,'g%!s+$?G!s=&b!#~H/O!%8S~!%8S03Q=?O3!&#C-!%87$!$u|'\Q?Sf9O2SBgQ1]QA3!$I,%7O2SBhO2SBi!}f'F!%\z,1pQB^f6!#i5A!#hoO!%#/$!%~K3U!$BX,!$#s4fIfj!%84+!,?k~!,?kd!s+$!#6q,1cQ@f!vr-B_O2eQ5iQ5Q!uj,!,`X'Q?]O2g04RZ!sC,!#6&~!#6&DB`QBaQBbQ!#4n<Q@4Q@:!%=T&!&'s7U!$,0,!xO,!$MB,!xN$Y!%=a7!$MB~!$MBoO2O6!#<T,<!#<T+;!#<T7=O4eSBj!#<T,@Q;XQ=G!$N#&!#<N+k!%M;~!%M;~!%M;@!$K?~!$K?~!$K?^!#pA-@C!,Qy$B!&Rv'Bm!#^%AlQ6hQ!%K8~!%K8<!$KB6f5Q1cQA6!zk/nO2SBoQ1hQBnQ!%JGv!$KJ~!$KJrBp!#XW%!}q+Bk!#~Y%k!%IRD;>O2SBq!#r77q!#r7<@O4eSBr!#3`,AQ;W!%IR:BkfBQA?QABQADQBp!#r9N;>!#r9XA!tp$s!#r90V!#r90EQ;UQ=GQ7CQ!'z@~!'z@~!'z@~!'z@,7BO2SBtO3SBu!#3P'v!#3PAu!#|k`!tB%wO2SBx!{5$w!#|k~!#|k~!#|k%y!#|k,7!1<;%7C!#|kD;CO2SBz!}Z8z!}Z=E!{h${!{V-FQ;T!%2|6C!#|k2y!}XPC!}XYF!tn$|!tn-HQ;SQ!$d[9!$dI$Bk!#U^/}QBkf5!$dI~!$dI~!$dI~!$dI~!$dIoBl!$dI$B~!#w0H~!$dI~!$dI[B!-+v$C!$K'%C0!$dI~!$dI~!$dIkC1!$dI$B}QC1!$dI~!$dI~!$dI$!$d9JBl!$d9/B~!$d9gQAk!#Fz,C2!$d?'C2!$d?<Q!$cv~!$cvpQ!$cq0Q;zQB}Q!$c^~!$c^}!$c&,!$b9D!$aVD!$a7J93!$a72Av!#aj%!$a4~Q!$`y,Q!-/u$!#`i-1cQ@!'m~,!$a;XQ!$`b~!$`bu!#AmEAy!%?+,!$`TF;G!#x:AHO4eSC3!#L[0R!#L[0JQ;Q!$/B-!-K2&Q1rf:!#q0&rQ!#4$+r!$?k~!$?k~!$?kR!+,p'6iO3SC4Q8_QC4!$?yQ1p!&VF+O2SC5QC5!$@0+!/$},!$0e~!$0etr!$0^+r!$0WErO2SC6Q1h!s`'SC!6af%!s<,sO2SC8!$0B$C6QC7!s+$8Q<v!s/$6!$0B%C6!$0BErQ1r!$04&r!$0,~!$0,~!$0,K!#H:Wi!%DW/SC9!#UUF!,zm'SC:!'gqg!|^+SC;!sVAC4Q6hQ!,x},!$2fF!z@&!}5%f0O2SC<!#VI$7mO2SC=O2!#H~-!-<u/C>O2SC?Q1hQC>!$3J9q!%sW+1A!$3J~!$3J~!$3JO7B!$3JEI!#:6AJO4eSC@!#:60P!#:60!,QN'f!/9&&!#XD%L!#oE+NO2O3SCA!t/4OO4eg04SkSCB!sw%O2SCCO6!s$ug04TLSCD!tN/!,T:%?Q;xO3O4SCEeQCEg04UYSCF!t_$!t~'7Q<`O3SC!,ec%!un$!,U%0!,U;4!,Ux'!,VU'!,W&'!sJ,!,X&&!,XW'!,Y='!,Z2'!,Z]'!,[0'!se,!,[e&!,\:'!,\e+!,Vj'!,]p'!,^H&!,^s+w!sS4!,`H'!,`u&!,aS+!,a{'!,c2'!,dH'Z!sn4!,eX'!,f,&!,fX+S!sS4!,h''!vt+G!sJ4?!z#'!'|]0!s$gSCHO3SCIf0O4Q!y9+7Q<`QCIO4SCJeQCJg016MSC!$l&$!0+2%7:Q7RO2SCL!1?l67:Q7UO2SCMQ7VO3SCN!sG6XO2SCOQ7YO3SCP!sG6[O2SCQQ7\O3SCR!sG6^O2SCSQ7_O3SCT!sG6aO2SCUQ7bO3SCV!sG6dO2SCWQ7eO3SCX!sG6gO2SCYQ7hO3SCZ!sG6iO2SC[Q7jO3SC\!sG6:O2SC]Q7=O3SC^!sG6?O2SC_Q7@O3SC`!sG52mO2SCaQ7EO3SCb!sh6GO2SCcQ7IO3SCd!sG6JO2SCeQ7LO3SCf!sG6NO2SCgQ7QO3SCh!tR6hO2SCiQ77O3SCj!sG6eO2SCkQ79O3SCl!sG6cO2SCmQ!%/<'!8yJ%SCn!sS6bO2SCo!sS$W!sS0p!sS5!1M{%!1Q2$O2SCq!s^$[!s^0rQ6<O2SCsO2SCtO2SCuO2SCvO2SCwO2SCxO2SCyO2SCzO2SC{O2SC|O2SC}O2SC~O2SD0O2SD1O2SD2O2SD3O2SD4O2SD5O2p+02:QCKQCNQD5p+026!s4$PQD4p+022!s4$RQD3!6d]$CKQCTQD2!6hN$CKQCVQD1p+01f!s4$XQD0p+01b!s4$ZQC~p+01^!s4$\QC}p+01]!s4$^QC|p+01Y!s4$`QC{p+01U!s4$bQCzp+01Q!s4$dQC!7>B%CKQCfQCxp+01I!s4$hQCwp+01H!s4$jQCvp+01D!s4$lQCup+01C!s4$nQCtp+071!s4$pQCsp+070!s4$rQ6<p+06oQ1Q!+/\$!s$E!x?,CLQ1SQ<!,=%&:!,=%V7!,=%:8Q!,=%-7!,=A4!,=%07!,=%17!,=%17!,=%RD6Q:=O2O!/P,,=QCM!uh&D6!,pr,dO!y{$7!sT4O!sT,;0!sD4Q!sr6!3z~$SD8!sT4S!sT,:t!sD4U!sD-J!sD4W!tV-B!sD4Y!uJ7O!tV%9!sT4[!t8-Q!sD4]!sD-u!sD4_!sD-K!sD4a!tt-C!sD4c!tt-pQD9!,pM$D:!sO4e!sO18!sO&;!sO4g!sO17!sO&<!sO4i!v?1K!x;$SD!y45k!sO1>!sO&>!sO4m!v#-d!sD4o!v#-L!sD4q!sD-N!sD&6<!#wB$!s$ESD?eQD?eg04VmQD6!#7f%_Q6v!',U$X;SD@O2SDAQ!1y]$D@Q6pQ:=O4Q2_Q!s=/7TQD7!s=6WQ;0!s=6ZQD8!s=6]Q:t!s=6`Q:J!s=6cQ;B!s=6fQD9!s=51dQ:Q!s=55<Q:u!sk6>Q:K!s=52lQ;C!sT6FQD:!t&6=QD;!sT6MQD<!t&6gQD!vw62dQD>!uE6PQ:d!s=6VQ;L!s=6ZQ;NO4Q2nQDAO!#EcKSDBO3SDCeSDDQDCQCKQ1\Q3GQ1!8A-$1!,_8R!s%~Q12Q7lO!,_F@DE!sGA!s$ESDFO1SDGO2SDH!#U7%!#U:&2UO2SDIQ1hQ2UQ!sJ%JO2SDK!sM&3q!vX$!#;A%1VO2SDLO2SD!779&!,E93NQDEO1SDNO2SDOO2SD!#H;$!'[,3!t<%QO2SD!76k&!++7'{O2SDSO2SD!76?&!$gz21tO2SD!u5$!#H8$\Q@8Q1hf8!sd&WO2SD!#H2$!#_=,7mO2SDYO2SDZ!v$0!&#+-D[!sT$T!uJ-11Q!9>K%D\O2SD]O2SD^!sh1W!sh-_!sh$!s8'Q!v+%`O2SDa!s[1[!s[-b!s[$[!s[1cO2SDd!#D~$DeO2SDfO2SDgO2SDhO2SDiO2SDjO2SDkO2SDlO2SD!u\$nO2QCKQ3GQDH!&&J5!uP$cf!-4E+2O3SDoO!&&W+DoO3SDpeSDqQDp!si69O1f=O3SDr!s\+:QDrO3SDseSDtQDs!&'82:!$JX':!uk%u!sa+>QDuO3SDveSDwQDv!$r[~!$r[X7Q!,{W1`!$an~!$anq!x3%!w[%!v~~!v~]!$hau?mO7SDx!$[dI!-V`,!#4K$y!#ed&Dz!$hgT?pO2SD{!$q&$DG!$hg93G!yb~!yb{O4QCKQDKQDn!s/$IQDJ!yv~!yv~!yv_!yc@<M!#mg/!'/_$D|!zHI!'{X%c!$#y'!z:PQ1]Q3~f0!-s=%D}!#l?-2TO2SD~!zL;E!+zc&5d!#51~!#51~!#51~!#51~!#51Q!#tME!+','O7SE0!z9I=cQ6hQ!#5P'!#5MT1]f0!7NT&E1Q1hQD~!#5U<!zi$!z2$O2SE2!z<~!z<|!#5c%MQDmQCKQ3qQDL!zP~!zPj!#@[+r!&U''+05E!~T~!~T~!~T~!~T~!~Ty!-0F%`!%&2+7!#A6T1V!%&q]!~a$2!9dc%hf1!st$!#9f8q!z;~!z;~!~S'PQDlQCKQ<pQDOp+06n!zT~!zTm!$N:8!':I:!&}$$A@Q9IO3Q8SO!++m>!/?hC!,gv\i!z}Ba!{d,5p!{d7!t>RgQ8s!&Lia=<Q8e!$SN+!tXZ=>!&O%0!#L4LN!-{n+E3!$Trg!&K$H=@Q1\f6Q1]f4!wS%!&JW&8O2SE4!$__$f5!&DM$8}!sE%=C!&Jv$hf5!u1$!$U,c!&IL;TO!'r9%E5Q3LQ5m!${-1X!sN/b!s0&fIp+02jp+05`p!+#k&KO=!vZ$!#4b~!#4bpRQDkQCKQ7vQDQ!#@7~!#@7iA=QA>!'M34\!#@8~!#@8~!#@8~!#@8]!%9tJ>_!#8n&MQ!+>I@!$e?D!+<uD!+;`D!%8+O!sH;!+8|^!&^]-DzO8!$dYuB!&ZmB@5Q@7QBgQBi!&Yn%8{f!-WW$f6!#N<0!#6P`i!#6V7!#6D$!%2L3X!#6:+!#6N,!%2L,m!#6J0J!#6O$!~&%!#6O~!#6OpTQDjQCKQ?\QDS!#O`~!#O`q1hfUQ1{O2fUfW!#O^~!#O^~!#O^~!#O^~!#O^q!#Nw+{!#Cy,6!#4I,E!'c>ISE7!#O2/hf0!/Xt'hf1!s2$!#O24SE8!%S+&fU!yh~!yhx!}~&VQDiQCKQBWQDU!}~~!}~u!#{^%T!#{^%!s5,p+07F!~9~!~9~!~9~!~9~!~9<!%]n,9X!#YIOB\Q9]!#dk:!%]''!0f,%!xg~!xg~!}8'XQDhQCKQ@8QDW!#<8~!#<8tT!#<8$TfV!|}~!|}~!|}~!|}^QE7Q!#9P,T!w$~!w$x!{>&ZQDgQCKQC6QDY!#@N~!#@N~!#@N\C9Q<5!#?q,C;!#zpRC<f1O2QC?!#5^77n!$ga0B!#FK~!#FK~!#FK~!#FK~!#FKQ!$oS/!$ndFN!#nI[!$nQ$hQC>Q7m!#nC97k!yU~!yU~!#3f+^QDf!s/$[QD]!$0W~!$0W~!$0Wy!-Sc%!$0W/!#[4+u!$0&U1^!$0&&!'rN7!#X^$!#X>'!#Wz$!#|D~!#|D~!#|D~!#|D~!#|Dy1!#|D`D\!#|Db1!#|D,D\!$/{<1^!z@,O2!zL~!zL~!#56+aQDe!s/$_QD`!#TH~!#THuW!#TH'mO2!s5,p+07E!#_[~!#_[~!#_[~!#_[~!#_[t!-g`'!#_P-3!#_PJ9!#_P4m!~>-N!#_P8:!#UQ+W!~A-!yp~!yp~!~A'dQ6<!s/$bQDc!~A~!~Aw[!~A1[!wO-D!#Ud~!#Ud~!#Ud~!#Ud\9Q!{d/[!{d-!w;~!w;~aO4!$yr=!$`x-g04YISE;!$yd%;!$ydV8!$yd:9Q!$yd-8!$y|4!$yd08!$yd18!$yd18!$ydRE<Q::O2SE!#Nl%E=QDG!$2S&!$cr'E;QE<Q:CO2SE>!sO&>!sO>DO2SE?!sO&?!$?y$!sO8EO2SE@!sO&@!$5L$!sO8[O2SEA!sO&A!tI>_O2SEB!sO&B!#pN'!sO5`O2SE!%m{%ECQ!:{I,!sO2aO2SED!sO&D!sx>bO2SEE!sO&E!0;o-!sO2cO2SE!&yU%EF!#Er$!sO7;KO2SEG!sO&G!v==;MO2SEH!sO&H!sO'!$wD<SEIeQEIeg04ZSQE<Q!$w/$2MQ1nO2SEJQ6!'r$&::QDGO4SEKQ2_Q!s@0C!s@&L!s@4DQ1VO4SEM!s@4EQDNO4SEN!s@4[!st&O!s@4_Q1{O4SEP!s@4`Q1tO4SEQ!s@4a!sZ&R!s@4bQ7mO4SES!s@4cQD\O4SET!s@3;K!u+&U!s@4M!s@&VQ2nQEJO1SEW!}1;SEXO2SEYeSEZQEYQ1QQ6<eQ6<eg04[b!#3g%<!#3gV9!#3g::Q!#3g-9!#4#4!#3g09!#3g19!#3g19!#3gQQEWO2SE[eSE\QE[QCKg04]1SE]!%>B%!#6U&=!ulW:!ul;;!ul0:!v+5!ul1:!ul2:!ul2:!#6US^Q6yg04^?SE_Q2]Q:IQ:!/wB+E`Q2qO4SEaO4SEbQ1\Q!v/-!sc$Q!s^&N!sP&cO4SEd!sP?M!sP&eO4SEf!sP?R!sP&gO4SEh!sP?W!sP&iO4SEj!sP?q!sP&kO4SEl!sP?v!sP&!};$n!sP?y!sP&oO4SEp!sP>;3!sP&!s'$r!sP??!sP&sO4SEt!sP?D!sP&uO4SEv!tv?I!037&zO3SEwQ6!xq$xO4SEy!s^D5?!%$i,1Q2P!$~<'E!su${!su&|O4SE}!suD!8eS/1Q19!su,~O3SF0!su%F1O4SF!#8q$SF3O2SF4O2SF5O2SF6O2SF7O2SF8O2SF9O2SF:O2SF;O2SF!sX$=O2SF>!$zE$!#:$$78O!'lg%Q72!&&i$?]!'~i7:!$z]$>!$z]/F?O!$z#+F?O3SF@eSFAQF!/zB6;O1f!sJ$B!s\+<QFBO3SFCeSFDQFC!$z]2<!$:i'<O1O2SFE!sa+@QFEO3SFFeSFGQFF!#Sg~!#Sg]!#Sj5!'TV:9J!'T;/!s2;!-q[-FH!#T]C!$SMU!'>m->|Q<WO3SFI!$S[I!t$F!/>Q/!;Ch&O3SFJ!t24uO8SFK!'CQD!#W<9?9!+UT0BDO8SFL!$DZM!%s#-!#M]$cf1!/^g$FMO2SFNQ6?Q@E!#Vx$SFO!s/%Q!+Tk$3!|m&!s]$!&2n%!#WK%SFP!$D59!'U9,72fGp+05b!-n\~!-n\q=r!1<1'FQ!+|S,B!-:a$FRO1SFS!s<&7!,7q$eQ5BQ72!'Q}$!sd+T!'Q},FUQ=y!sA,VQ69!#Gw+FT!#Gl$FT!sE$!w%,WQ=}!s[,XQ1h!tV&2SF!9BC$!s7$!sf%]QFT!'R00FZQ>2!sf,[QFR!u-'2!'R0-F\Q>5!sN,]!sN,FTQ71!sN,^!s_$!s=$!'R0O!#6K4H!#76$L!#760_!#5u'HQF_O3SF`eSFaQF`!si6IO1fMO3SFb!s\+JQFbO3SFceSFdQFc!#762J!#76'J!#76$e!sa+NQFeO3SFfeSFgQFf!#76%!#7&/!#6|E!&XGE!$NX'!$SMD!-^{'!+5l'!,j~'8NQ9I!#D5%!-^j5k!$em29IQ>g!#Dg'!-^u%Fh!t7&Fh!$T@+O3SFi!#8<'!'SZf!#6iY6hQ!#6Q'SF!1#O,!#6'91Q8sO7O8SFk!t`Z!,'wVFJ!,'w1SFl!#s2HFIQ!-Wx1FJ!&;~$Fm!-W{$F!1#^'!'TwD!-UMq?>Q!-TK>?@Q?;!$jMF!tDRCQ!-S$>?EQ!-R8$!#<>Y!-R5<=O6SFo!#x4K!&M_0:!-sr$8e!'8\+SFp!$Zv&SFq!$[#wB!'Va+i2|4__p!-Q7$|!#3gG?LQ69QE!1Y,&FrQFR!,35'SF!,3N%!$k=$70O!-P+'Bf3O2SFtf7O2SFu!#8j&!#6D%6!,3}$!-Nb$;!#Hi$f6!+8=$Fv!-NW,<Q1]QFv!0#r+!sY%>!#ID%1pf6!-O5$Fw!s-&x!sd-?!sd$x!0$X5?VO2fA!#J4&f7!#J3+!#@<'!s+2SFy!sA8!#@c0!'XPS!s+$|f0Q3wQ?_Q?`Q<U!%P$$fJ!#<V%zfDfJfCp!-NM'KfIfOfPp+032p+05Cp+05Gp+05KOCSF{!yE$!#Az|!#AD5!s+$!'YPr4!#A0+!&P~$E^Q:>O2SF|!xR+!xt$F|!x,,O2eg04_KSF}QE^QE`O2eQ2]p-0g04`VSF~!#QI%EaO3g04a3SG0!#Qj,g04b=SG1!sL-SG2O4Q!sv%G2O2!,A$,101eQEbeQCKQEdQF>QCKQ8@Q!/DU$?]O2SG3Q!#P8$!#O`$!#O'~!#O'b!#{lT!0Hw,?o!$-;O<8Q?s!|S4U!%L6/bO3SG!+og~!+og\!#J06!xU~!xU:!&v=F!xas!%K~J!/P1$!#;/+G5!y6PD{!#7A%1!+H8$!|Z%6!yH9!%Kt'dO3SG!1&H~!1&H\!+v1A!#5D8;O2SG8!+KA/QG8!v0/9O2e!#4J%:N!#5B'Q!#5=+cO3Q!#58/Q!#53+cO3SG:!#53+:!#535d!#53$fQF=!#_7,6!t]+75!#_7,!{i<!{c$!{o%!#]E~!#]E]!#\R~!#\R'=HO3SG;!#[F2!#[A/!#ZVe5?O2SG<O2SG=Q!#ZJ'!#Z$G5!#Z$~!#Z$|!1nR%G>Q!#Yj+4!#Yj,5!#Yj%!sN'?!#Yj,G@Q=y!sA,A!#Yj/G!#~i%G?!#Yj0GBQ=}!s[,CQ!#Y_-!s[%]QG?!#Y_0GDQ>2!s[,E!#Y_,5!#Y_-GFQ>5!sN,G!sN,G?Q74!sN,H!s_$!s=$!#Y_O!#Xz$!#XJ$!#Wm~!#WmD!%=u2M!s/&Bd!/5S%!/86$GI!sP&GI!#W$/GJ!#h>DL!-0';GK!sA0!0$h24!s6&@=f4!/41+GL!#3/Y!#WAG<PO7O8SGM!#WAY!#VSJG;Q8_Q!#V7M!/%AQi!#Um$?<!#T3D!++hO!#S6&SGNO!,oWbB!+&a3B!#RvE69Q=B!}7'OQ!#Ra-4Q5?!#Ra-2O2f5O2SGP!#R^'!#Qv$7Q1]QA\!#Qa,8!s8&!#RG1:Q1]Q?P!sO-!-{2$P!0Sd85!#Rc$GQO2!%0w$!%@_%!#R<=SGR!#R0K!#Q|SFzf!<7w,K!#Ql%!#Qg/?SGS!wz$!#Qg~!#Qg~!#QgAKO2SGT!#Qg0GT!#Qg/!#CF&M!#CF6e!#CF=eO3SGU!#CF+U!#CF5f!#CF$hQF<!#CF+5H!tZ%6~!#C>A!#QX~!#QX~!#QX'!%iSQe!$Y?V!%iB+cQD~!/b%%!#Kp8!%i@+f!$I:~!$I:q!#R8~!#R8~!#R8P!%h[Kd!#R8/!yAPE1!~a&D~!/hW$!'Z$1!$fl,!%hE+h!yA~!yA_!#R1WQO2SGV!|3&!#5f&V!v',!#5f,R!#5f6g!#5f=gO3SGW!#5f+W!#5f5h!#5f$jQF;!#5f+1cQ6}!+@j$GX!te+6}!#R9F!{jq!{d$!{p%!#R9~!#R9k?3!#R'w?s!#QnP6}f:!#Qn~!#Qny!2>0&GY!#Qn+!/q]+BQ6}!/qR+!sN$Z!#Qn-[Q!/qM%!sA$\!#Qn0Z!#Qn%Z!#Qn1]Q!/q=%!s[$^!#Qn0Z!#Qn%Z!#Qn1_Q!/q,%!s[$`!#QF+6}!#Qn/aQ!/q$%!sN$b!#Qn,Z!/q$-Gc!/ut%GZQ!#Qn~!#Qn}!#Q/,!#OwD!#O4~!}B$!/W[$!#O46!#M=~!#M=?!#M134uO2Q!#Lx,!#K>lQ!#J`~!#J`~!#J`HUO2SGd!#J`1d!#J`7W!#;x6i!#;x=iO3SGe!#;x+e!#;x5j!#;x$lQF:!#;x/5AQ!-K2-DuO2SG!2MK%Gg!t~2g!#<9~!#<98!#K4FUQ!-ME7!'g0/O2SGhO2SGi!uR$!#6_&iO2!5\&,A!so9!-ln/O2SGjO2SGk!#7:/!{v&!#=m<!|i3!#^u=!1|i+OQ8P!$7+,!#^t+SGl!#^rC8X!+ub-!s20!-{p7!s+$Aq!sO0!-|&,O4SGm!#j}~!tS$]!v7$!w#$nQ?{O3SGo!#@'?!t@Z6hQGn!$I]IA!0`%C!%fd^!%xX/BD!$2h'Gp!$2d_!'L:@!#m}&4Q4HO2SGqO2!#C2+1h!2Fm%Q1\Q8wf7O2SGrQ8wQ!%vH$:O!$I`,5!$I`/!s+5SGs!#8kE!28c;W!%vM&GtQ3!3O{+!%g5$b!sH+!sR+!}z;!sL0O2SGuO2SG!#@s$f5!0:y'cp+07Mp+07N!'xS~!'xS]!#Nn$!#Ea9!#7`%!#E^+!v&8;!v&+;O!1Z&$Gw!#F,+5AQGw!#8O%x!#F8$!s6&!#F5+Q=y!s;'!#F//5i!t@0FEO2SGy!ss&z!#FK%z!#67/Q=}Q!sI&!#FE/!sq2!u3+=!u3+=!x7%{O2SG|!t2&}!#Fz%}!#Fz/Q>2Q!sI&!#FL+!y@;>!t/+>!t/%~O2SH0!#9,%!#GN'Q>5Q!s<'!sz,!u':?!sz+?!w8&H!$MW$QH!$MH'Q5AQ!s<'!sq>@!sq+@!sq'2!s[+!#HS~!#HSd!#443!#;O9!%xV-!#sO'!#;a%!,[m'P!0&m$H3!$Kn/!#;h,H4!#;h2Yf!#;s6AYf8!#;m93!#<D6WQ1nf8O2SH5!s_0!s21>v!#sp%H6!#;zB!/8@E!#Jw9!#t:F?@O7O8SH7!#L+~1nQGo!#t:Q!$IL<!$GuEGn!+74m<OQ?!-5NE!%~',!#to'H!%|~jzi2}4__x8!s4$}!#=Y/B!,Y%E!%}@$!#72$?\f:!#UM'H9!#O%/9Q1cf5!,Y1$SH:Q1cQFtf:O2SH;!$Hn+!$HB%!sV$Bh!+7M/!#tU'9!0Q@&>O2QA^!sV&6!#tU?H<!#>e7!#>VB!,X]-}!#>h-!s+$!1Iz%7vQFzfJ!#>a,!,X_0_!#6?%[!#6?'[O1fKf@fOfPftp+05Kp+07POASH!&68~B!#QB~!#QBFpO2SH>!#OB0H>!#QB7q!#QB6k!#QB=kO3SH?!#QB'H?!#QB5l!#QB$nQF9!#QB/7<!#f<$H@!te+7<!#Q%~!#Q%\!#OM-EQ8G!#OS$p!$9O~!$9OD<LO3SHA!$9O~cf1!-1-$HBO2SHC!$9OQ<f2!$9O~!$9Oz!2|'%HD!$9O,;!#GX+7<!$9O%!sN'E!#f_,HFQ=y!sA,G!#GV/H!%6L%HE!#G:/SHHQ=}!s[,I!#G@/!s[%]QHE!#f_0HJQ>2!s[,K!$9O,<!#f_-HLQ>5!sN,M!sN,HEQ7!#8T'SHN!s_$!s=$!#f_~!#f_~!#f_~!#f_SHA!#f_~!#f_h3x!#f_~!#f_~!#f_~!#f_EuO2SHO!#<C1O!#<C7v!#<C6m!#<C=mO3SHP!#<C+P!#<C5n!#<C$pQF8!'l:%G!%b6$!/m4&1cQGw!&R4$!t^%!y7$O!#<p+Gf!#fh+f!sO,!$2v~!$2vk!{>3!/1L~!/1L~!#=k'!/1L~!v?$!/1B&!/18%aQ!/0xnVO!/0x6!s<$b!s0'!#Hv'+02cp+05!s@$Lp+07M!/0x~!/0xQ!$5m~!$5m~!$5m:!#PP8!+ejr!-x-'!{|D!&SLp!ti@!-/Z$!$7Z,O!$vip!#TM;KQ1nf3QA0O3!&Rk+!#6h$@n!#6h+!}4X!+cHL\!}=&X!}=+X!&RR-Kfqp+05d!}7%!#is~!#isb!$9c?!#:[$aO2QAaQGf!41~&!#=E2fO2SHQ!#Gg%!#=E&Q!#;e-!#=E'y!#=E6o!#=E=oO3SHR!#=E+R!#=E5p!#=E$rQF7!$H`,J!tZ+5I!#RW~!#RWh!$9m~!$9mFBB!#RIwBU!#R4P5If4!#R4~!#R4y!6_'&HS!#R4+!,jH+BQ5I!,jH+!sN$!%?I-HU!,jH&!sA$!%?I0H!%?I%H!%?I1HW!,jH&!s[$X!#R40!%?>%H!%?>1HY!,jH&!s[$Z!#p{,I!#R4/[!,jH&!sN$\!#R4,T!,jH-H]!s_$!s=$!#R4~!#R4~!#R4~!#R4S!,gq$!#R4~!#R4d58!#R4~!#R4~!#R4~!#R4E~O2SH^!#R41^!#R46;3!#;m6q!#;m=qO3SH_!#;m+_!#;m5r!#;m$tQF6!$9m5G!+zU,SH`!~Y&a!t}2a!$9l~!$9laGi!u8/b!#}_%!#6D$b!$9R4G!+O0,!#6Z/!{>&!#ImO!$8Q,!$7?~!$7?$Go!+AS$Hc!#=J?!$4c~!$4c&QGq!%Op,!$4f,!$3pW!$3^OGv!x-2!$3A~!$3A~!$3A4!}5&!$3A/Gw!{D/d!#?B,AQHd!}e&e!#?M$!s6&!$3&0!s;&!$3&5G!+Lq,SH!$EG%H!/?:%Hg!|'0Q=}Q!sI&!$3%5G|!sp/h!sp&i!#?t%i!$2g3!sI&!$2g2H!+I3-Hj!~$&!$2M0j!s`3!tO$H!+?2-H!$DE$QHk!$26/!s<&!sZ,2!y_2Q!$1t~!$1t~nQ!$0w,!$/Sf!$-h~!#l5$c!#A#:!$+<l!s+$!$+4Z!$'y0QH!-n2,Q!$'l,!$&kxQ!$%r~!$%r~!$%rG;>O2SHl!#?H1l!#AG7?!#AG6s!#AG=sO3SHm!#AG+m!#AG5t!#AG$vQF5!$%r0D!$%r%n!te+7D!#VA~!#VA~!#VA~!#VA0!$%r'BtO3SHo!$%r~cf1!+M'$2!$%lQD!$%l~!$%l|!4#R%Hp!$%l,C!#>B+7D!$%l%!sN'q!#V^-rQ=y!sA,s!#V^0q!#=}%q!#=}/SHtQ=}!s[,u!#V^0q!#=h%q!#V^1vQ>2!s[,w!$%l,D!#V^/xQ>5!sN,y!#V^,qQ!,Xt$!sN%z!s_$!s=$!#V^~!#V^}!s%%!%k^q!%jF[!#=,K!$Do;!%dB~!%dB$!s+$!%d:KFrQ!%cz1BO2Q!%cf,!%a\~Q!%`i~!%`i~!%`iG;CO2SH{!#=61{!#=67D!#=66u!#=6=uO3SH|!#=6+|!#=65v!#=6$yQF4Q!+6`$81QG!5^5&]!&5\%2SH}Q!7As%4bZSH~!t@+7S!+^q$6lO3SI0!#=Q~!#=Q;!#yX]Q!%0DW!-&%g!2f:+I1QG5O!+fvG!-%Z$FNQG!6/;-!0tx/dO2SI!+f0~!+f0i!s+$!#<u0CKQH}QI0!#D,~!#D,h!yK4!$X[%!yP+!xo@<WQ8eQ=W!#CE&!xe:QH}f!3'c~!3'cog04cZSI3!~x,1Q4d!%lv~!%lv~!%lvPI!05RISI4!t=&<8QFN!#;p3USI5Q!%ll~!%ll~!%ll~!%ll~!%llk!#N[$<X!'xF&9O2SI6O3SI7!%AsUSI8!u$&!%m,&QFM!s{$!$0K0!yR-9Q!%lv~!%lv|!y^65vg04doSI:!/V2'4d!#AX%!#[c$!v~&;!/Pr+I:Q2WQ1]g04eI!/Vi6!2d%$=3!/Vi~!/Vi~!/Vi=8eQI6!#9EBI;!#9E~!#9E^SI<!+}W6SI=Q1=!#Ea&1g01ehSI>Q1<f0O2SI!%hv%I?Q1cQ71Q<lO2SI@O2!5^,%f1!&@j5<O1Q1cf@!&AU/I!4-t+<QIAO3SIBeSICQIB!si6=O1f!sJ$!4-o+>QIDO3SIEeSIFQIE!s\&G!3L]+BQG~O3SIGeSIHQIGg04ekSII!uU+Q!uP%4O2SIJO2SIK!uS$JQI@O2SIL!#Hc$!s<+!ui%29O!&g$$IMQ<uQIKQIL!sJ3!,2e,29O1SINO2SIOO2Q<wQIKO1!,3;@IJQIJ!uF&!tg%PQI@QI!2&a:cQ!2&aDc!sS&!s|%!2p//c!2p/9IQQ71Q7!xA'71O2Q<lQINQ=4OBO<O6f3O4QIM!~;~!~;Y!uR%!~A3!/x;[!#E1@XQ8!2FhLmQ6hQI7!#:7&7!#LE_!,d7%!tIO!,cs,SIR!#XAH!y}'!$qR$Z!/LV$hf1Q1cQ<Z!#8e%SO!$qv'!0<;$Q1hf2Q=h!|:%T!#WK4f0!}6&NO2p,1SfIO3SIU!tN$!#6-~!#6-Wi2~3Hx!#7s$~!s+$!$DG02i302HxpB013!}&&O8!&{O2Q!&&7$70O2SIVO2QG!/O|%!#UC&Q!#U>,1SQIVO1g01^VSIWQ1pQ4z!2iE%!#UU%!#WT$!#W40EwO4!#W\4x!#W\=xO3SIX!#W\'IX!#W\5y!#W\$}QF3!#W\&!+-G%p,1SQE!&+Y&!#Wm'5?!s;$SIY!uP57b!#Wh-Z!#Wh~!#Wh~!#Wh~!#Wh9!2j[+I[!#GAF!&IK'!wR%\!&IN1!#XPNG!1nc%f1!x\/!~4/Q!#XR~!#XR~KQIYQIZ!#XR~!#XR~!#XRJ=HQ8eQI\!#F3CY!#XR~!#XRpQ!#XM-4!#XM~!#XM~!#XMT[!#R1J]!#XM+G=!#Qy6^!#XM~!#XM~!#XM~!#XM~!#XMr=IQ!#XB$_!#XBW`!#XB2G<!#XB@a!#XB~!#XB~!#R9/4Q!#R&14!#R&%b!#R&-!#QE$!#Pm$IHQIGQ!#PL+4!#NY%c!#PB&bO2SId!#PB%c!#Ov,4!#PB,eQ<uQIcQId!sJ3!#P2$f!#P2%c!#P2HIPQIbQIf!#P#_IQQ74Q74!#ON&4!#ON9e!#ON~!#ON~!#ONg=I!#ONT_!#ON4!#N3W=K!#N3/=K!#N3%!?=#$!#Ms6Q!#M_~!#M_^!s+$!#MX7!#MRG5?O2SIh!#}Q'G8!#KC2!#K861SQIhO1Q!#M]$Ez!sm$!#M]@{!#M]6|!#M]=|O3SIi!#M]+i!#M]5}eQCKQF2!'UG%1\Q8F!#M]-~!#M]23x!s;$SIj!#M]5_!#M]-k!#M]~!#M]~!#M]~!#M]9!0Iy+Il!#M]P!wR$m!#M]]HC!#M]+~!#M]~!#M]~!#M];jQIk!$#1~!$#1~!$#1KLQ8eQIm!#M]Cj!#M]~!#M]};!#M]~!#M]~!#M]Tl!#GLJn!#M]+HC!#G<6o!#M]~!#M]~!#M]~!#M]~!#M]rAF!#M]%p!#M]Wq!#M]2HB!#M]@r!#M]~!#M]~!#M]/;!#M]2;!#M]%s!#M]J;!#M]%t!#M]&sO2SIu!#CR%t!#M9,;!#M],vQ<uQItQIu!sJ3!#M]$w!#M]%t!#M]LsQIw!#M]c;Q7!2|4%Q7;!#M]9v!#M]~!#M]~!#M]gAF!#M]Tp!#M]iAH!#M]/AH!#M]%x!#M]~!#M]~!#M][3xO2SIy!#M]/!#KC0!#K861SQIy!#M]+~!sm$!#M]?F0!#M]5F1!#M]<F1O3SIz!#M]+z!#M]4F2e!,n4Ag04fR!t-/!'j|$!t1$O2SI{QEaQ2_QI{QEc!s/'e!s/'g!s/'i!s/'k!s/'m!s/'o!s/'q!s/'s!s/'u!s/'x!s/'|!s/&F1Q2nQI{!,_:@SI|O4SI}eSI~QI}Q9eQ6vQ6vQD@Q1nO2SJ0Q2MO2SJ1QJ1Q6vQ!s7$p-0f0!sM+p-0f1g04gaSJ2!4v{%6yQ1=Q2MQ!-]r'!'fx$C!'fxV@!'fx:AQ!'fx-!sM+f@Q!'fx7@!'fx1@!'fx1@!'fxQf!/5<%O1f!3y=$311si321kn200112f000121131132!s:&3!s:&2f12h!|I$3SJ3Q6y!vy%Q6y!vt%!'gi$O!8}W+4SJ4Q2_!wN$!sS5;Q70O4Q4dO4SJ5!sN&!s/+!sW6K!t+46!t+?5?!t++7!sN=QQ4zO4Q4hO4SJ8!sN=U!tK49!s{@q!s{+:!ts?4u!sN+;!sN=p!tK4<!sS=u!sS4=!sS=fQ1a!sS1>!t}?3x!vr+?!uu?5G!uM+@!sN=~!tx4A!s{@8!s{+B!xg@8!ts+C!sN<;!zj5D!sS=C!sS4E!vr@!$<y%!sX0F!sX&!wU?;Q7B!u3+G!sW'?Q2nQJ1O1SJHO3SJIO3SJJO3SJKO3SJLO3SJMO3SJNO3SJOO3SJPO3SJQO3SJRO3SJSO3SJTO3SJUO3SJVO3SJWO3SJXO3SJYO3SJZO3SJ[O3SJ\O3SJ]O3SJ^g04hlSJ_!#5z%1c!3Ft'BO2SJ`!$uL$JaQ1cQ1pQ5AQ1pQ3K!%&0,J!%5l$SJcQJ`O!%%n,SJdQ78!$FV'2W!vJ+1SJeg04j=SJ!0@C&JeO2SJg!'k18Q1cf?!$A5/JhO!$@5&;QJhO3SJieSJjQJi!$Ax8f@O3SJk!s\+=QJkO3SJleSJmQJ!3Nl&G!4gJ+AQG{O3SJneSJoQJn!$HQ~!$HQ~!$HQ>6i!#ZeB!$L-,!wF+!#Zw~!#ZwpSJp!3OQ'!zb$q!$v&'!%8X$!$v'&!zx$!9=e&!sP$r!$v+,Js!3OQ'!sB$t!$v,/J!41|%Jr!$v,0Ju!3OY'!s\$v!$v-/!s\%]QJr!$v-0Jw!3OY'!s\$x!$u_+J`!$v/-Jy!3OY'!sO$z!sO-!ui$!sP,{!sa$n!t:$nQFQQFUQFVQFWQFXQFZQF[QF\QF]Q!'fS1=rQ!~<+|!$y\+Jb!vW-c!$y\$!sN+}!vV/~Q=y!sA+K0!vU1}!vU&}!vU1K1Q=}!s[,!%8a0!s[%]QJ!&D/0SK3Q>2!s[,4!v&-c!vS/K5Q>5!sN,6!sN-}QJb!sN,7!s_$!s=$!'iTaW!#4n$[!#4n/K8!#3n'WQK8O3SK9eSK:QK9!si6XO1f\O3SK;!s\+YQK;O3SK<eSK=QK<!'iT2Y!%@l'!3?F$K!5Xj+]QK>O3SK?eSK@QK?!#5/%!#4{/!#4uE!#4]9!%5XD!s%%!'iK2!3G@'f!'h|,O!#F`%!'iK5[!s_4!3Jj39GO3!'i_,!'ia'!tJ4!3J^'!'jo'MQAo!tJ=Z!sM,!s/%!&F>->gO3SKA!tB4!#7T$O3SKBO3SKC!#7^'!&Z~:!':@&:!&Ep/:O2SKDf:!&ZW-!s4/!4i}'!s+&Z!sC0:!sC0H5!sC2!sz-!&\$3!s+&X!sv>AY!sv=!4>A3!sa1!uS%9O2SKE!sk2!&H9&O4SKF!#Z2C!s=9!3I:P3yO2SKGQ!3I::2QO!3I:,kO2SKH!3I5-KI!%&jZ!&IhDE!u7G2DO2SKJ!'pD0KK!tk%L!tk[!%+WI!-tT-KG!1$Y$!-tY$!'oG4bO3QKJO3SKM!v]-N!v]|!#{dE!v`%4mO2SKO!#`5GKO!w/0!u:%P!w+~!v~1W!vy9mO3QKOO3SK!1Qw,!vv~!vvI11Q3y!#:0$R!zW+SQFo!tm_!vQJ!~0/FmQKRO3SKT!v;L!t&AH!'xH/!u@D!$^hV!105,Gn!3PK$KU!vc+V!'t}:>O6SKW!$^jaBCQ!&l3+m!0MM$KX!#i<H!zh%X!/cA'!s7%BC!s/&!#36%b!3T/$6iO3!#6J+7SKY!%~F&SKZ!s1'!%O%li334__x9pB0133i345__x10!s5$!3H2$!%OFQ!s%%!3G}'5!#GQ&=f:O2f6!#GD,K[!#G6$f<Q1hf:!#G+1\!%9z,pQ?T!%P2,!#HK&f5O2SK]f;!s{/^!#H3%!3oc&!s|1_!&V'1!'wt06O2SK`f<O2SK!%Xh+!#I',f<!'vP$!s@&!sr'f!&GS+f7O2SKbf=!%[o,!sJ%!&Ez$!sq&!&Va$;!&Va&DO!$7X&BFQ1cf:!#Vu$Kc!#kh'Kc!uw1!sN$!sj$!129$!#H&'2O!%eK1!s+/SKd!sA;!s++!#oc'!s+$!%SfE33!s+$4!#zy$!s+$!4z[0hfV!#K6%e!ve&HO2SKffBfHfOfV!3Gl0PfW!3Gp$fTfUf[f\p+03?p+05XOFSKg!{N$!#T&p!#S@5i352r2pB2135i362q!s2%6i373H!9SB$37i383H!9Sa$38i393H!9T$$39i3:3H!9TG$3:i3;3H!9Tf$3;i3<2r1!s2$<i3=2q!s2%=i3>3H!9UE$3>i3?3H!9Ud$3?i3@3H!9V'$3@i3A3H!9VJ$3Ai3B2H9!s2$!uo%!%@Qr:Q!#mTC>!#mTV;!#mT:<Q!#mT-;!+Uf4!#mT0;!#mT1;!#mT1;!+UNRKh!4uf8O2SKieQ!s&'9eQJ1QJ3QJ5QJ]Q!#au&!uu$3J!%5`%<lg04kaSKj!$v4&lO2SKkQ!#`5$!#_]$!#_A$I!#7d$!#ZZ0Kl!sP6!#~z~!#~zY!$0i>!&h_9!5$JA!%0N$!$sr'SKm!/XjI<[Q1]QI!3K5$SK!&Cx$!5$<~!5$<|!}/>Kh!'v3$Ko!4\M-O2SKpeQ!s&&SKq!zd1\Q!s806QJ[!zv+QJaQJdQ76!#h{'JeQJfQJgQJpQJqQJsQJtQJuQJvQJwQJxQJyQJzQ!#_@1G>QG@QGAQGBQGCQGDQGEQGFQGGQ!'l41J|QJ~QK0QK1QK2QK3QK4QK5QK6Q!#\i[!#\+$!#[T$!#Zw~!#ZwG!#Y++!3{y'!3}3-!#Y5$NQ>d!#Xv/Q!#Xj$r!|Z+!#UGD!#SrD!#ROD!#Q#D!#O5~!#O50=H!#O5$!#Nt6!#G#v!#Fw$!#FnbK[QK\QK^Q!#E835?O2Q!#D|,!#B`~!#B`4Q!#Af~!#Af-pB213!#@~$!#A9$!#AL%!s+$!#@1$:!s+$!ws$3!ws$3=!s+$!tj$3!tj$3!tj$3!tj$!#@a~!#@a:Kh!4U38O2SKseQ!s&'!#6E+7QJZ!#>=44!#>=$QKjQKkQ!#=^~!#=^~!#=^D!4jaB!$mj$!#=^,t!#=^I=LQ1]QIg!#=^%u!#=^~!#=^~!#=^=Ko!$a|%!#=S'veQ!s&'!yw,8QJYg04mDSKwg04ng!st&!?$=%SKx!#=\+42Q3~!4N$%=n!6uV'=nO2SKy!$Gm5!#}h~!#}h~!#}h=!41T+!#}hE5=!#}c~!#}c`SKz!s/$!#J21{!x5~!x5k!#3RW!xJ@=a!#^v+=cQ=WO3SK!42PNK|Q>z!#_d$=!3E@&!#4:I1]Q=f!#Yc%0!-_k$K}!%jC$K~!#Z>+~!yd$Q=g!#Yv%!#4\%2sp!#4]~!#4]ri3C4FRfvpB213C!#;qBQO2SL0!3w6-O2SL1eQ!s&'!#4v+9QJX!#K62GX!#K6bYQG[QG\QG]QG^QG_QG`QGaQGbQ!'eT1!#K6~!#K6~!#K6E!#JL~!#JL~!#JLhP!#JL~!#JL~!#JL84u!#JL~!#JL~!#JL~!#JL~!#JLaU!#JL8L2eQ!s&'!#5[+:QJWQKwQ!#C;4!3{u$=nf0QKyQ!#=|~!#=|~!#=|p!${z$4qO2O3SL!1}UNL3!#>+dK}!tI$SL4!#=z'L4!#=z~!#=z~!#=z/p!#=r@L0!3rQ-O2SL5eQ!s&'!{2,;QJV!#RX3!3q{$=nQKjQKy!#RU5!#FS6!#R|~!#R|~!#R|CR!zjG=Q!zj+!45sV!zW$=!4nu$!5k#~!5k#~!5k#&!#S1=!3^I,O2SL6eQ!s&'!zP,<QJUQ!$T80!#se+5BO2SL7!#|F$L8Q!$T=/!3PW-L9!sR&:QL7!#|H-SL;Q1cQG!+v:$!#F8,g04ooSL<!#F=%=r!tD3=!$Iq+!'c6/eQ5B!t3%!3vY-!sZ%>!$$b,L?Q=y!sG3@!$J'/L!,Z4%L>!$%#0LAQ=}!sa3B!$J1/!sa%]QL>!$J10LCQ>2!sa3D!$Ig+L7!$J7-LEQ>5!sT3F!sT->!sC+!sZ,G!sk$!sC$!$MD$!'fP7B!$HY'B!$$p$SLH!t/$!'l5AC!s^+C!s^'I!w>,5AQLI!vK&Q5i!s3,!#BZ'=y!s;'!'l2>!t=+D!t=+D!t='!+z;%LK!wc&K!wc0Q=}Q!sI&!'lH>>IO2SLL!sq&M!ws&M!&`F3!sI&!'l/D!7:3/!tw%N!sa%!&`]0!s<'!'l+C!7,Y/!sw%!7P^$QLO!sw+5AQ!s<'!sq>H!sq+H!sq'P!s[+=rQ!}T+Q!xk,L9!|\-:!x<&!sN'R!|V/S!xB$!sA'T!|P1R!wk&R!wk0SLU!wn$!s['V!|J1R!wU&R!|J2W!wX$!s['X!{n-:!|D0Y!w/$!sN'!&~;,LRQL9!sN,[!s_$!s=$!#QZ~!#QZ[!#LbD!s%%!0{V:>eO3!$P+2!$QP4>n!4rK'!#v1+!#vn2!#ve3!,==-!s/&OQH3!sn4!$Po&O3SL\!$Pl8X!6;'3!4rw6;O2f<!$NA,<!$O~EH5!sY05!sC0KD!sv=!'q;1KE!sQ07!tm6<!tmAO4SL]!#VFB!#@g?9M!$DV+?}!1}K$L!00-'L_!#UsZ!$GlCKWQ!$Nc%L`!#W$~!$Nc1!$PB%CO2SLa!4+m3X!#L-$b!$O+,!$Nk-Lc!#YD~!#YDMLaQL^O3SLd!#YG:!wutS!$HA:?O6!$L>~!$L>%La!u`$!$L0L!u>;!$JY;@O6!$L:D!wbF9M!40F'L!#R/&!s}`!+QN%}!srJ!#T|V!-CD%a!t1'!vA:A!vA0!$Kt+O8O8SLe!#`Q~34i3D5__x11!s5$Di3E!s5$!%4s$EpB!&^R9!#;<R!$L9+f4!21:%Lf!$L'%>Q1hf=!#?Z1g!$L'/1cf;QA]!#KS-Q1cQK]f!#JD/h!$K0/!#J/$f!#J-2i!#bO/=Q1cf9f8!#BH$j!s|$`f?O2SLk!$L-7?O2fC!$L-4?!s`$bf@!$K|-!$Ko,>!$Ko&!'ka%!tI%!2V;+>O!&]d&af!0?0,^f=O2fI!s7+B:Q1cf!'u\%Ll!sr'QLl!$LK1!'C,$pf=!/3\$!$LKH!s+/SLm!sMD!#eO_3D!s+$EpB!&cY8!'[t-hO!'[t&wQKeQKf!$Le$!#Ge'!'}`2l!#Gs%h!#Gs'hO1!$M0%>!$M01!7;@$]p+07^p+07_OKSL!|t%!#g+~!#g+~!#g+~!#g+9p!#g+9oeQ!s&'!#WN+=QJT!#ua2H@!#uaaHDQHFQHGQHHQHIQHJQHKQHLQHMQ!'tV1!#ua~!#ua~!#ua~!#ua~!#ua~!#ua-<L!#ua~!#ua~!#ua83x!#ua~!#ua~!#ua~!#ua~!#uaau!#5[9peQ!s&&SL!$PQ->QJS!'w1&wQ1n!t-8f0!su1!yt$O!#6=+!#\1+gQGw!#el/51SSLr!#6H&!#mz~!#mzf!|<<!1$N~!1$N~!1$NA!3e=BBlQ8e!1@u~!1@uOA7Q1]!1@[z!'M<&p,1Sf[!3c|3WO1!'MI,!{W'!2SZ$cp!'xb'p+07NO=SL!~#%!#rQ~!#rQl!'Ls%!'nM&!A1?$!#3nAfO2SLt!#eG$!#3q1ueQ!s&'!#3n+?QJR!$Mz4;!$Mz~!$Mz~!$MzQ!3JDB!%n/$!$Mz+Lv!#ytIAIQ1]QIx!$Mz$Lw!#yo~!#yo~!#yo@!%bA$!$Mz&LxeQ!s&&SLy!yz-@QJQ!$1P8!2Z&$!$1P~!$1P~!$1Po!,>7'!$%NGe!$1:g5GO2SLz!#V%+z!$1:~!$1:~!$1:Q!2L5,O2SL{eQ!s&'!zt,AQJP!#Q@25J!#Q@bSQHUQHVQHWQHXQHYQHZQH[QH\Q!'sb1!#Q@~!#Q@~!#Q@~!#Q@~!#Q@~!#Q@-BA!$kI~!$kI~!$kI98!#Q@~!#Q@~!#Q@~!#Q@~!#Q@a~!#Q@9|eQ!s&'!#5[+BQJO!#=Q99!$G{~!$G{~!$G{|BAO3SL}!$GsN}!#=_h8O2SL!$^o+L~!#=_~!#=_~!#=_R8!#=_-M0eQ!s&'!{&,CQJN!#LQ3!2GB$!#LQ~!#LQ~!#LQM!2a[B!zF%BJQI6!$GOXBM!z3&BL!&;\$!$GO~!$GO~!$GOD!2@$,O2SM1eQ!s&'!z+,DQJM!#6&+L8Q!$FX$He!$FX2Q!$FS'L=QL?QL@QLAQLBQLCQLDQLEQLFQ!$CL7LH!#wx,5!$C22LI!$G},M!%Gg+Q5AQM!++#&Q5i!s3,!$Bs-!s;&!$Bs5LJ!s~/3!$<D$M!4-t%M4!#|9/Q=}Q!sI&!$B\5L!-Rk,SM5!sp&!-'W%M6!$B[3!sI&!$B[2L!2;B,SM!;v[$!$BD1!s<'!$BD1L!$KZ-M8!sJ%M8!$B,-!s<'!sZ,P!w;31nQLQQLSQLTQLUQLVQLWQLXQLYQLZQ!$?<~!$?<~!$?<3!$=E,!$:YD!$9vD!$93D!$7[~!$7[Pd!$9K+!#H|5!$0N~!#H|&3Dp!$0<pLfQLgQLhQ!$-k0QLj!{E-!$-^,!$'q~!$'qFQ!$&N~!$&N~!$&N~!$&N?;!%M99M9eQ!s&'!#:M+EQJL!$&N3n!#X4bpQHrQHsQHtQHuQHvQHwQHxQHyQ!'u81!#X4~!#X4~!#X4FC!#X4~!#X4~!#X4ft!#X4~!#X4~!#X487B!#X4~!#X4~!#X4~!#X4~!#X4`!2'\7O2SM:eQ!s&'!#5[+FQJK!$%l8Hd!#I$/!$%g~!$%g~!$%g~!$%g~!$%gK!2C^B!#RD%l!%rE'!$%r~!$%rNBo!#SD&!<AQ,!2C\x!$%2~!$%2s!#[:;t!$K8,!~:2;eQ!s&'!$D?/JQ!$5q/GQJI!$%%4C!#[V~!#[V~!#[VRv!|8Hu!#[V\!9,5%QBw!#[V~!#[V~!#[VJ!1h4,O2SM<eQ!s&'!$0//HQLyQCB!s8%O2!1f'D!s$/g0536SM=!tS&KhQ!&S]%4QJ^O3SM>O3SM?eSM@QM?Q5{Q6]!&St$MAQM>O2SMBQ1KQMAg054BSMCQ1}g055OSMD!|N$!s%~!s%3;MO1SM!1Aqc!s$'SMFQ6lQ2_Q!5P=%!s/~!s/FnQ2]!&f}@O3SMGQ2_Q1?QD@O1Q<aQD@!7j,,MH!sD6F!$q?$!s<'!sJ8U!sJFT!sJ1!s<&\!s`?!sn8{!sn7;1!tPF}!s`87!tPS;G!sn8I!$so$!s<&O!1KcGSMIg056iSMJQ2GQDBQEX!:&D%2_!%{{M<!%{{:=!sM's!sM0!%|;+!%{{0<!%{{1<!%{{1<!%{{DO2QI|O5SMKO7Q!~}%LdQMLg058;SMMp,2fxQ1}QMDQMFQMGQMI!uo&I|p+07@!uqQ=!uq;>!uq0=!v15!uq1=!uq2=!uq2=!uqESMNQ9j!%~o$Q2!;WH%7>Q2Ig059LSMOQ:<Q9`O1SMPQ2_QD@Q9r!#IV$!s4,!#?:%!s9':Q!sB,4c!sP/4d!s4+;L!s/3:u!s/&D;!s8'!uo$D@g05:[Q:ig05;iQ98Q:{Q;7O3SMQ!{A%;IO2SMR!sx'I!s/&M!tW':l!sA'N!s8'!8X#%!ti&qQ:uQ;0!|4%!|q$!tZ'!s/';0!s8'8!s/'<!sr't!s8':!sv,;C!sv/:J!sm'B!sR'9!sA'K!s['rQ:7!vL/:8!s40!/]C%!}a$3!s$aSMSQ2_g05=7SMTg05>CSMU!/Sw%4dQMR!1Wo$MTQ!s=/:{!s=25?!s=$!8R-&!sB0!8bQ$:e!1XJ$MT!u+,SMVQMEQ!/bZ$!/e_'!/eN'!/e='!/e+'!/ds'!/db'!/dQ'!/d@'!/d/'!/cv'!/ce'EVQ!/cn13!Cah&DF!#;]$W!u3%!sJ0!#Q}%!sB87!s=84c!s=9d!s=9e!s=9f!s=9g!s=9h!s=86o!s=89s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=8:0!s=9!xh9:2!s=93!s=94!s=95!s=96!s=9!z'9:8!s=99!s=%!/k~<!s$cSMX!tC$_QE`!s/&:N!s/'M!s/'R!s/'W!s/'q!s/'v!s/'y!s/&;3!s/'?!s/'D!t1'w!s/'{!s/&F0Q2nQE_!#3V&SMY!tv;ZQ!'-i'E_O2SM[Q!/b>$!t0%:N!v]%!s=0?!s=93!s=8!8fr$!s=5v!s=9q!s=9W!s=9R!s=9M!s=&nQM[!#8X6SM\QMY!up&J1QD@O2SM]Q6y!s4%QJGQ;I!t#&!s=/FQ;G!s=6E!#8-1!sB/D!sB>CQ;7!s=6BQ:}!s=6A!sp>@Q;!s=7>!#:-+!s=/=!sp><!sB>;Q:\!s=6:Q:T!s=69!sp>8Q:U!s=66!sY>5Q:F!s=64!sY/nQM]!#HrJ^O9SM_QCI!#Rd%5{Q6vg05?OSM`Q6]!25/$2SMaQ6yQ!s9,Q!s[$O4SM!/XI%Mag05@^SMc!#G#+6l!#G&%!#Iy4MN!#Gs'dQ!26>&8QMbO3dQ6mg05AeSMeQ16f0O1Q16f1O!9{b$KQ16f2O1!90g$!#ma%I>!9_B$!s/%!&p;$Mf!#mi%!sI+!0Lq$!s/$0O2!sc&6f3O1!9Jw$!sV%SMgQMf!sB&4O1!t$$!sB&g05B!@1u&3f0n20!';l&12!s-%0i3F2b!%0Y$Fi3G2b!%0t$GpB012hSMhQ!uM4MgpB113F!s+$GpB1!sO$if0Q1<Q2HQ1SQ2GO1SM!&G9&2G!w;%!uM$!sK%!uO$Q1<QMjO2O3d!+DV%xSMk!Cqp&f2Q<iQMAQM>!s+$!#XH&!&KX$A!&KXV>!#Kh:?Q!#Kh->!#L$4!#Kh0>!#Kh1>!#Kh1>O!&KXQMlf0O3i3H1l!wE$HSMmf1QMC!z\7dO7f0O6ONQ!95a'1\g05BgSMnQMlg05D2SMoQM_O1SMp!z7%\Q2!zM$2]Q!CtS$5E<SMqg05FJQDBg05GXO2SMrQM!1>N$2qO3SM!#uT$=Q!BSN$O2SMt!26%%C!zw'u!#hV,4!tY%HaSMv!'B:%?QMlQM_O4!97K:A!#N]%?Q2IO5SMw!97N'0Q!2#s$!uJ$IkSMx!uJ&yO2O1g05K3SMzQMl!se$g05L@SM{!sJ&|O!@\A$O!941%!{8$6O!:4E,1\QMn!yf&B!yfW?!yf;@!yf0?!y~5!yf1?!yf2?!yf2?!yfT}Q!xf0!x5+!x++!@=+%SM~!x+2Q!x#+@QM}!x#@!@@@%7!@@@$SN0!x#5}Q!wr%QMzQM!s|'!w`9Q!9=oN!;2y%7!;2y$SN1!9=r,9a!9;t%SN2!'LG%!9;wP!;2i'7!;2iB7!;2ia7F!|b$N3!#7X&!wM%!v5%O2SN!$|{&!:b31!zz1D!zzWA!zz;B!zz0!sM+!'I&+!zz1A!zz2A!zz2A!zzSN5!zz=N3O3SN6!zq<BQN5!zq5!y4-!zW'N5!zW-N5!sb%!zW4!w+0E!w+WB!w+;C!w+0B!wD5!w+1B!w+2B!w+2B!w+T7QMpf1!w+5!zY+G!#3$%N8!w5<CQN7!#3$?E!}]&C!}F&9!}]-!wO&7!wO/7!sS%!wO2!~xP!Aj<%7!Aj<$SN:Q!~dZ!Aip'7E!~dC!AiLa7J!~d%;!~d;<!~d8!zX+G!zXWD!zX;E!zX0!sM+fD!zX9D!zX2D!zX2D!zXT=QMpf3!zX51Lf6f1O2QN;O3SN>!zU<F!v6&H!v6WE!v6;F!v60E!vN5!v61E!v62E!v62E!v6T?!#505:!|_+4!|_'?!|_/?!v-%!|_3!vx57!'c|$!zM$K!~X'@!w%<!#HU&I!w%WF!w%;G!w%0F!wA5!w%1F!w%2F!w%2F!w%TA!#4|?I!#3a%G!#3a%B!wC+5!wC'A!wC/A!sS%!wC0!#4zO!At1%7!At1$SNC!#4zZ!Ase'7!AseB7!Asea7!Ase=SND!#4w7!zI29!zI-!<?S%SNE!zI<J!zI&L!zIWI!zI;J!zI0!sM+fI!zI9I!zI2I!zI2I!zITF!~L6C!z/+8!z/'F!z//F!v-%!z/1!vJ/K!vJ&M!vJWJ!vJ;K!vJ0J!vb5!vJ1J!vJ2J!vJ2J!vJTG!}m@M!|T&K!|T&H!vd+9!vd'G!vd/G!sS%!vd-!}kP!A{;%7!A{;$SNI!}k[!Azo'7!AzoB7!Azoa7!Azo=SNJ!#?d8!yj'M!yj&O!yjWL!yj;M!yj0!sM+fL!yj9L!yj2L!yj2L!yjTK!}66I!yP+<!yP&!uq%P!uqWM!uq;N!uq0M!v15!uq1M!uq2M!uq2M!uqTL!{t/!#7{$!{t1!{_9Q!{_&O!{_&M!vL+=Q1S!$&L$NNg00N9SNOQ!s%'!sY%7Sg05MISNPQ4!,k&$!vC$N!%H/'!;@I$2O3Q7bQ!sL&aO2SNQO3Q7_!s9%fO!sH%!s5&!9o]/O!vo&NO1O3fNO!9o]$!#9T$!B&<$O4SNS!+'4'!xh0!uB2!xh+Q!xhWN!xh;O!xh0N!y$5!xh1N!xh2N!xh2N!xhTTQMP!xh+!#43$QMVO3SNU!xkB!;JN%7!;JN$SNV!vO+>QNNQ!x^2PQ7SQ!xY2O!xY+O!xY0!xN0P!xN=P!vU&O!xN$O!xN0!D;6$!:i%&ef0O1QNSQMhQ!#i-&9aQNN!#h~%9`!#h~19a!#h~'NN!#h~/!#@D&M!sM$`!Dnw&<!sj$dO3QNNO3Q<iQ1=QNNQ1=!v^;!B1^%7!B1^1@f0!vZ3R!vZ,Gh!vD9R!vD=R!vD&Q!vD$Q!vD-!vA+012ySNX!#_0%O6!u%;!<Md%7!<Md$SNY!u++?!vm$!u,1Q!xa6P!xa+P!xa=Q!uC=Q!uC&P!uC$P!xa0Z!uF'!z,$!#<iQS!w/$!vF%<SN[g05NFp!5jY\!xP$!t#,!ux,R!ux+RO1O2SN\Q71!:hc+!'ce,!sP$cfV!$Qm,3SN]!zh'fRQN]O3SN^eQN^!sf6SO1fWO3SN!0OY+TQN_O3SN`eQN`!'dJ2!1rs/O2SNa!s^+XQNaO3SNbeQNb!$R+~!$R+u!$Qj?<XQ8_!,T1+!$Q]EK!s]$ZQ<ZO3pB!$QP~!$QP{CSNc!|-ST!~3&S!~3,N\!}^$!:Ep$R!s5%<SNdg05Oj!|IbU!t=&T!#5Q,j!{g%e!t@&S!s8$SNfQ1aQ74!|Q8S!|Q%W!|Q1g!{>+SQNgO3SNheQNh!sf6TO1fXO3SNi!sY+UQNiO3SNjeQNj!|Q3U!|Q+U!|Q%!'|H+YQNkO3SNleQNl!|Q~!|Q~!|Q9=IQ8_!,+r+!|QK=KQ=K!|Q~!|Q~!|Q%m!|QSUQNOQNe!#;6'9;Q!z{$!|E%ng05QRSNo!|HbV!#<o+U!}b-a!#<Y-SNp!:Pb+T!sC$!#H%%qfUQ7;!|Z8T!|Z%X!|Z1r!#9R-rO3SNseQNs!sf6UO1fYO3SNt!sY+VQNtO3SNueQNu!|Z3V!|Z+V!|Z%v!s^+ZQNvO3SNweQNw!|Z~!|Z~!|Z9AFQ8_!+go+!|ZKAHQAH!|Z~!|ZnSN!3bu$!|]4y!|]S!{O%p!#De+U!#:,$:QNq!s2$<SNzQ!|^dW!#FR/V!|a-k!#F<8V!|#%{!:ZW/U!sU$!|s$fVO2SN|!#FU/V!#FU%UO1O3fU!#FU%SN}!}C;U!}C%Y!}C1~!#:D-~O3SO0eQO!sf7VO1fZO3!;b8%!sY$WQO1O3SO2eQO!0}u&G!2wr+[QGuO3SO3eQO3Q!x4:O4!x4S!v}%{!#Id+N}!x5+|!s3%<SO5!#4W$!;_'D7WO8SO6g05S3SO7!xjT!BjU+Q!C3g'p+07XQ71!#?n&uO2SO8f0!%2M;!#49~!#49PI4QI5!0Un-6?O!0&Y~!0&Yp<iQ2MQ4dQ2!%OO&71!9E`'SO9!+d4%012hSO:!wU~!wU;!+zF^I8QI9!0T/-6AO!0$y~!0$y{Q1]QI@!wR$SO;eQ3[Q1@QO8O2SO<g05TSSO=!|G,>O6!xG/g05UiSO?!CMiF!}E%O8SO@!xx-!3py$hg05W8SO!39#&1nQ3AQ1!sd&O2O4SOBQ2_Q6w!sH+p,!;Tf&!s>1!%1>-!sC66!sC?!;Gp/!sC2!;Gq0!s`3!;Gr/!sC3!;Ec+^O4Q2nQ6w!#`q0SOCO3SOD!,d,$g01jYSOE!uX&QOC!s>%!#4a~!#4ai!#At@<Y!#AJD<[!#Js~!#Js|!4@1'1O2SOFeQOFe!ww~!ww~!ww-Km!wwEKn!ww~!ww~!#5P%=OO2SOGeQOGeO7O5QO?Q!#4P$<lO3eQO<QO>O6!x9~!x9j!%90+!x?3!+qk[@@!1;d0!%2_@^Q8e!4nV+!%;\MUSOH!%;>,\Q9\!,fk$]f1QA0!%:o,!%:W0USOIf0Q5tQ3`Q3^p+03GO!,&P~!,&PoOESOJ!EMOB!#L#%XQ7SQO8O3O8SOKQ!#GAi!t'&Y!#lX5X!#Tm'X!#lX&SOLQ74QNQ!#LA7!sW$cf\!#LA/OM!#hR,OMO3SONeSOOQON!si6YO1f]O3SOP!#V%,OPO3SOQeSORQOQ!#Vd2Z!tu+Z!#E+$!6JF+^QOSO3SOTeSOUQOT!#IT~!#ITX]QI^!#IT/@!#IT~!#IT~!#IT$4!#IT,V!#IT/WQ!xb%!x2%!wU~!wU-!#IT_`QIa!#IT/B!#IT~!#IT~]QIb!#IT%X!#IT&NQO2SOYQ!#IO$1aO2SOZ!#IO0!#;L&4!#Hv1QOAQOBQOD!,X'$Q!#E{0!s9%!xY~!xY9!#A&p=J!#A&D=L!#A&~!#A&}=Ne!s&$!wk~!wk~!wk,Kt!#EoEu!#Eo~!#Eo~!}k$!#Eo$[eQO[!#Eo/4!#Eo&YQ!}l$!x9~!x9jOHQ!#C/3H!#C/~!#C/t\!#C/EQOL!#gv&O8SO]!#C,m!#C0%Z!#C0+K>!#rq/O^Q7;!#i9%ZO2SO_!#C+7Y!#C+$]!#C+0`!#{,,O`O3SOaeSObQOa!si6ZO1f^O3SOc!#h',OcO3SOdeSOeQOd!#C+2!/ys/O2SOf!sa+_QOfO3SOgeSOhQOg!#C+~!#C+XnQIo!#C+/A!#C+~!#C+~!#C+$;!#C+,i!#C+/jQ!xb%!x2%!wU~!wU-!#C+_qQIr!#C+/C!#C+~!#C+~]QIs!#C+%k!#eZ'_O2SOl!#C+$!~3%m!#C'8;!#C'1SOn!#C-,;!#C-4!s9%!x[~!x[9!#>ApAG!#>ADAI!#|D~!#|DkO!%u'$!y'1AKe!s&$!wn~!wn~!wn,Lv!wnELw!wn~!wnn!%ym$!}s7!#C4$qeQOq!#C4/;Q<lO3SOreQOlQ!}x$!x?~!x?j!#C76I!#C7~!#C7ts!#C7G^Q7_QO_!#C7$t!#C7p!#C:%[!#C:+OS!$,J8[!#Be$u!#CI'!$,4/[!$,4%ZO1O3fZ!$,4&OvO2SOw!#Cm7Z!#Cm$^!#Cm0x!#_=-xO3SOyeSOzQOy!si6[O1f_O3SO!,=R+\QO{O3SO|eSO}QO|!#Cm2\!#Cm'\!#?E$!$-O+`QO~O3SP0eSP1QP0!#Cm~!#CmiB!#Cm~!#CmzOjQ!x?%!wg%!w2~!w2-!#CJpD!#CJ~!#CJ}!#C?,wO2SP2!#_E%!}^$P3!#C@-!#B}H!x64!#>d@!sU5!#:K6!#:@/reQP2Q!tj$!yL~!yL:!#:2fJ!#:2~!#:2sP4!#:2GuQ7_QOwO3O8SP5g05XMSP6!$t>L!Cao%7!Cao$SP7!$t>Z!CaK'7!CaKB7!CaKa7!CaK=SP8!$t>2fJQP6!u~D!=u&%7!=u&$SP!%9B+K!%Cy+!v7X!=to'7\!v7C!=toK!FC|,KO3!vD01LfM!%%Y,!=u&=SP:!vJ'!$ee2\!#?m,f!#?m8!$Zo$!$eO7\!#?j%[O1O3f[!#?j&P;O2O3SP<QCK!wM;!<u7%7!<u7$SP=!wM+JQ9aQP<!wN]]!sd$K!tg'<SP>!sl$!$DV@QP<O8SP?!ww9!<uN'SP@Q2VQ!FIV&!vn3b!#{{5a!#A7'!&&s$PAO2SPBO3SPC!#`8'PD!w8,bO2SPEO3SPF!w>9b!w>&a!w>$a!w>+GO2SPHO3!FK:6!y};SPI!z$3JO3SPJ!z'3L!z'-!<wm5SPKO2SPLO2SPMO2SPNO2SPOf:QCKQP>QPNg05Xg!x8U9:!$MK/[!zg$!#tM$PPf\O2QP;O2SPQ!xb,f!<UX&P;Q1!$Rn$C!sn3\f`!sm&f]O2SPR!w$0]!w$&\!w$$\!w$&O2Q9:QPR!%_/$!|`$OQ5{!t+6[f_!t+'\O2SPS!ts&T!#Fz%CQPTQPTO3SPUeQPUeQ99QPSf\f[O3fZ!;k7%CQPQ!t$&PP!#HV2!#dQ$PVO2SPW!se$WQPV!sL41cQO!/ry,O3O3O2O3e!t/,!|9,3eO?!wu$?QPMf0!s1$IQPL!{w,!{d'g05ZDSPXQ1}QPF!z-%Q7;QPHQ!s;&D!s;-E!s;'C!s;'4QNQ!s;%!|D$!s='1QPBf!2Om6!|R$cfe!#L%/PY!#Jh'aQPYO3SPZeSP[QPZ!si6bO1f!vP$\!s\+cQP\O3SP]eSP^QP]!#L%2c!}p+c!}p%!$pC+gQP_O3SP`eSPaQP`!#AO%5~!FgF$]Q1aQ2W!Fg_$SPb!$7v~!$7vS!&J'/!+&1'AW!0rT2Pc!#ZW'!+$S4!s+%9L!1-U-!s2<!1g/23Q9KO!:h_b!;8W'<K!&DI$!38L+!&\EB!$:68<OQ9O!0BEE!0L/,u!&NhW!&NV:]QD~f0O2Q1\Q<T!7|q$\Q=Af6O2Q9U!#7u9!&N34!0@J/!:>t,fRfNp+05np+06JO!9Z5$!#GL~!#GLQi3I5cst!9\6$3!s}%!#G[5SPdQ!~D%!}l%!}76!}$~!0JSr!|t:GK!18h7@=!1pp-!|Pb=:Q!9ue/!|EZP!t4A>|Q!0yQg!t3@!+$s$!19=+!:ph/!u{F!0L81!&YqW!&Ye=]Q=?!80'%f5!8z/$!0xU%Gr!#w%$f3!~N$?!0L&:!&YS<!~L0!'|u$42!/,~$!#B-$2WfSO1fTfOp+060p+06L!8yn~!8yn]!#YE,!~^=!vO&5Q2Wf4!#<O$e!vW$eSPf!~x~!~xE!#]~S!$ea3JO3SP!&j}v!wbd!wV>!#]Y+:!#7?~!#7?~!$eQ5LO3SP!?|\%!s+$!|5~!|5x!$eO+PBO2SPi!#bZ%!#Q7$j!#~t1!7`t'6Q2Wf!7Wi$Pk!/AA$1]QO9!6=q&012h!|t~!|tt!#7652!1OT=!<M'-!+JM1^QAX!+Iy6P!1Og2!;0d,@=!1Nw1Pm!#=Je!#;/'SPn!#<=B!#GkEGn!#Gk4SP!<`OC!7jY\KUQ<M!t?&!+@3'!s^F8b!7p}'!,ee'O7SP!<r:ZKV!9<,$Pq!sgZ@3!7IT$P!8Oy+!v4W!xD%!uZ,WO3SPs!v7NPs!&j@'!x0+!&sRc!#@_B3O2SPtQ1]!:,4$2T!4gr%Pu!6%l+GQQ3~!7m7$Q!20`$GQ!#bs$!5]A&<IQFw!:-8%PwQ!4Iw$9O2SPx!sm&@mQ1cf7!/D|$P!-Oq+PyQ29!221$O!&tM^!#MF3!;]G%Q2WfQO1fR!:&K%3Q!#MT,;SP!+n_$!#=>~!#=>q!vl$Pe!#7{'I@!vZ%eQPiQPjO6O=QPdQ!#A|~!#A|v]QI^Q!#Al~!#Al~dQOW!#Al~!#Al~!$]i$Q!#A\~!#A\~!#A\$X!$RS+!#AF4Pk!/3'$1]QOV!#A8~!#A8~!#A85!#@A,!#?wD!#?JD!#>jD!#=9D!#<rD!#<Sp=HO3SP{!#<SN{!#<S~!#<S3PtQPuQPvQPwQ!#;R35?O2SP|!#;R+|!#;RoQ!#:{~!#:{~e!}f+Ib!#:{&!~=&!#:{~!#:{|nQIo!#:{~!#:{wSP}!$95/!#:~~!#:~~IqQIr!#:~~!#:~~!#:~%keSP~!#U_&EO2SQ0!$UT%bO2SQ1!#;>;!86|%Oi!#;>-SQ2!#;A~!#;A~!#;A~!#;A~!#;At<LO3SQ!,@uNQ3!#;A~!#;AP3xO2SQ!,Ab+Q4!#;A~!#;A~!#;As!}i&Is!#;A%SQ5QQ0QQ1!#;D-!#7A1!~z+HO2SQ6!#a[&GO2SQ7!~{/Q2QQ5QQ6QQ7O6O=i3J3Ha!~u$3Ji3K3Ha!&f4$Ki3L3Hc!-=/$Li3M2v!s2%Mi3N2w!s2%Ni3O2a!s2%OQCKQPJQPKQ!5w7,fJ!5w4$Q8!5w43fJ!5w1$Q9!5w1$Q:!sD3XO2SQ;!5w-$Q<!sD3[O2SQ=!5w'$Q>!sD3^O2SQ?!5w$$Q@!sD3aO2SQA!5v}$QB!sD3dO2SQC!5vz$QD!sD3gO2SQE!5vw$QF!sA0iO2SQG!5vq$Q!wP$IO2SQJO2SQKO2SQLO2SQMO2SQNO!7wL$!5s4&^!@;?$1!9_/$=f0!vN$!|j$yp+02^QQ8fBQ7RQ5{!&eO$Q7RQ!GW~$2aQ2oO3SQO!$>+%6QCKQQ:QQN!t23U!t22V!t2/ZQQ9fBQ7U!t2-UQ!s|2<QQM!s|3X!s|2Y!s|/VQQ;fBQ7X!s|-X!s|3>QQL!s|3[!s|2\!s|/RQQ=fBQ7[!s|-[!s|3@QQK!s|3^!s|2_!s|/NQQ?fBQ7^!s|-^!s|3BQQJ!s|3a!s|2b!s|/JQQAfBQ7a!s|-a!s|3DQQI!s|3d!s|2e!s|/FQQCfBQ7d!s|-d!s|3FQQH!s|3g!s|2h!s|/BQQEfBQ7g!s|-g!s|/!ss2i!ss2j!ss/AQQGfBQ7i!ss-i!ss-O!//n1QPJe!$?Y$fDf1g05[Xf1QQOQ2pQ6mf0O5O2i3P2HrpB013!#:1$!sd+SQP!s/%i3Q4HAF!$,X$Qi3R4HAF1!s4$R!s:%!s2/i3S4HDI!sT%Si3T4HDI!sT%T!s:%!s2/i3U3Hms!s3$!/6j$xi3V4__rc!s:$V!th$Ui3W4Hinv!s4$W!03w$n211100001012!s/$0!&8o$xi3X3Hf!uK%X!sSEY2HR!sR$Y!sRC!s+$6!sL'0!sL-127000i3Z1e!u-$Zi3[5Hacc!uQ%[i3\4Hac!uK%\i3]4Hsok!s4$]i3^3Hfb!s3$^i3_3Hv!s3%_i3`5Hpin!sk%`i3a4Hs!=3v$3ai3b4Hs!=4<$3bi3c3Hbf!u>$!6:a$2|Q9dO1Q!6::+!<w6%!639,!63K'!63]'!<tt4SQ!64M2!64_'!<sK3!65=+!65O'!65a'n!s/'!66,'r!s/'!<os4!66u'!67/'!67A'!<nE3!67w'!681+!<m&3!68g'!68y+!693'!69E'!69W'!<jm3!6:5'!6:G+!<iS3!<i:76lQ:AQ;LQ;NO4SQQQ!<hr+QRO3SQSO3SQTO3SQUO3SQVO3SQWO3SQXO3SQYO3SQZO3SQ[O3SQ\O3SQ]O3SQ^O3SQ_O3SQ`O3SQaO3SQbO3SQcO3SQdO3SQeO3SQfO3SQgO3SQhO3SQiO3SQjO3SQkO3SQlO3SQmO3SQnO3SQoO3SQpO3SQqO3SQrO3SQsO3SQtO3SQuO3SQvO3SQwO3SQxO3SQyO3SQzQ!<=d1Qy!9,s0GQQxQ!;uV1QwQ!;`y1QvQ!;_C1Qu!;_C2QtQ!;Q]1Qs!;Q]H=lQ=mQ!;Pk,Q=sQ=xQ=zQ=|Q=~Q>1Q>3Q>4Q>6Q!;MD1!'z7L!83u7>NQ>RQ!;D[g!82+O!-s,'!;B-,!-rd,e!,I$5!-rV5!#~-1!8nQ-O!#~U2!;@8-!;?^A!,J<,!tC;!;?o+!s}+mQ!;>K3Q{!#Qq'!;$0H!s+$!0q#AQ?^!8':~!8':~!8':0?deQ!:uw2QrQ!:nd1QqQ!:m61Qp!:m62QoQ!:[G1QnQ!:@#1QmQ!:3b1QlQ!9ig1QkQ!9be1QjQ!9Rd1QiQ!9:N1Qh!9:N2QgQ!9281QfQ!90Z1QeQ!8cX1QdQ!8CS1Qc!8CS2Qb!8CSHA{QA|Q!8C#-A~QB1QB2QB3QB4QB5QB6QB7QB8Q!8@PpB=QB?Q!8>_~!8>_8!|{-!87{lQ!857~!857~!8572BHeQ!83y2QaQ!8'f1Q`Q!8&01Q_!8&02Q^Q!7qn1Q]Q!7c21Q\Q!7[g1Q[Q!7FK1QZQ!79{1QYQ!78C1QX!78C2QWQ!7/}1QVQ!7-G1QUQ!6kV1QT!6kV2QSQ!6Xj1Q!6kz0!#AF+f0Q2|QCA!9nx4QQO4eQ!6XAxQ!6X<9QzO3O4SQ|eQQ|Q!6X7$!6X#'QQQCHO3SQ}!6Rl5Q}O4SQ~eQQ~Q!64v$!4>i$!4<+$!/U$$!'q}$!'qj&!'>I2!'oQ~!'oQJ6lQ!'oQHR0QMIQ!'hU+R1dQR1Q!'hP3!sN%!'hP0!'fG;Q!'fB%bO1SR2QMSQ!'_e$MXQMZQ!'P;$M^O9SR3QQ!$on&5{Q!'J93!sF$O4SR4O2!w3$aQ!'J41!u6&!'Ip-R4!'Ip$Q!'F-9!'CD5!sl'!'CD6QMnQMlQMoQR3O1SR5!'C:7QMqQMrQR!Ahl%qO3SR6Q!'B^3Q!'BY0R3!&a+1!'B?7QMx!tJ&7!'=F'!'B5$QM{!s@&8!'B0IM}Q!u80R6Q!'?MB!ts4!'?38!tk-!sb&!tc:!&rPD!'>q0c!'>q&R9O4Q!'<eBN5!uW4!':3B!uW5!':37!uW,!':3&!uW4!tR'7QR5!'7g,R6Q!'7PB!tR5!'767!tR-!'76%!tR2!v{F:Q!vg%!'4h;N=QR5!'2D,R6Q!'20?N?!u56!'/d7!u5-!'/d%!u53!t@,!'/G>NA!t@6!'+a7!t@-!'+a%!t@0!vMFC!vM&!'&>;R6Q!'%y?NF!t{6!'#U7!t{-!'#U%!t{1!'#U0NG!s~6!&|o7!s~-!&|o%!s~-!uyFI!uy&!&zLCNK!ta6!&x$4NL!ta/!&u\%!ta0!sf/!&uB2bO1SR:Q!&s_+R;!&s_JNTQR2!tG$!&q'8!&pi/R:Q!&oC7R;!&oC/cQR!8?:&9!46{'!&oC&c!&oC'R:O!&oC<b!&oC,b!&oC$R:!&oC'R:Q!&mI$c!&mI3!&m/0cQ!&ka1N[QNcQNdQNmQNnQNyQNzQO4Q!&I]&O6QOJQOKQO\QO]QOsQOtQP4QP5Q!%5]CP7!y+%!%3:O!%2x0c!%2x+!%0\,!%/I4!%//0c!%//,POf:Q!#i]&pB!#iA2!s24!#i1/!s24!#i6%!s2$!#i-%p!#h~Gp!#hwGp!#hqg!tl$Z!s+$[!s+$\!s+$]!s+$!#|C$_!s+$`!s+$!+OV$bp!#g}'n10212y12401021113Z1112!$2+$y!s+$!'0cP6!#D$%4!w[$!#:T,!>gE&!=m=1!>gE^75!%8^'3!%8^B7!%;oa8!%8K<!#5^4ei3d4Eh!0s$$3di3e2!#lU%ei3f2!#lS%fi3g3Hw!s?%gi3h3Hw!s@%hi3i4!>B]&3ii3j4C14!sB%ji3k4C16!s4%k!s:'l4C1!>D'$3li3m4C14!{i%mi3n3C9!+U4$ni3o4C17!/4:$oi3p3_H!$$a$pi3q3SSW!s3$q!z07!zV/i3r3_H!$$j$r!sSEs2_H!sR$s!sR?!#s5$t2B!tm%ti3u2Cw!s2$u!sd%i3v2Lw!s2$v!spC!uL%!tp%!s+$u!tvC!}C+0!}C=!u8,1!u8<w3Wh!#rB$wi3x3AM7!s`$xi3y3AM6!s3$y!t[+!t;:i3z3AM5!sS$z!sSE{3AM!+mW${!sSE|3AM!+^z$|!x&E}3AM!$/%$}!sSE~3AM!yf%~!sSD403AM!s3$40!vsD413Q!,y@$41i423Q1!v9$42!s`?!t5%33Q2!tb$43i442Q8!s2$4!s_E53Q2!vE$45!sSE63Q2!wG$46!sSE73Q2!tU%7!sSE82Q!yW$48!sRE92Q!vC%9i4:3Q2!s_%:!y%D4;3Q2!zX$4;!t4E<3Q2!wE%<!sSE=3Q2!tb%=!sSE>3Q2!y%%>!yVE?3Q19!sS$?!t$E@3Q1!w9%@!t$EA2Q!t#%A!sRC!sF_!{?%B2ZWpB214Bi4C4L19!vK%Ci4D4L17!w[%D!uW?!sn%E3A01!so$Ei4F3Wao!s3$Fi4G4Wlbs!s4$Gi4H3Ww!s3%Hi4I3US8!s3$Ii4J3L4!wC%Ji4K3L8!vN%K!v{EL3L9!tw%L!sSEM4L10!|9%M!sTEN4L20!tW%N!sTEO4L2!s4%4O!sTEP3L6!tW%P!sSEQ3L4!tV%Q!sSER4L1!{/&R!sTES4L1!#53%S!sTET4L13!w4%T!sTEU4L16!tX%U!sTEV2L!uZ%V!|3EW3L1!tU%W!sSEX4L14!w2%!$1:D4Y4L16!tW%!#GICi4Z3L!#6y%Z!sSE[3L7!w1%[!sSE\3L5!uY%\!sSE]4L1!#7|%]!sTE^4L18!u+%^!sTE_4L15!u,%_!w3E`3L8!xa%`!sS?!#3>$a2G!t#%ai4b2G!#;p$b!s^+0!s^83i4c3_H!s_%ci4d3SST!s3$d!tmEe3SPB!sS$e!sSCpB013p!sLHr!sLHs!tmEf3SSS!tm$f!sSEg3RTC!sS$g!w1C!#M^N2!@OP%2!@OP;2!@OP'2!@OPb2!@OP'2!@OPB2!@OPa2!@OPOe!yu'h2A!}=%h!zV?!wX%i2A!#@&$i!sRC!ys20!ys~!ys+j2A!|p%j!sREk2A!}|%k!sR'1!yqgF!yq&D!yq<C!yq+C!yqZ!Fn/'E!yq+C!yq'!Fn/:G!yqbH!#TQP4l3HHIpB214li4m3Hfl!s3$mi4n3HKF!s3$ni4o3HIN!wM$oi4p4HOU!#5?$!yODi4q5Hstrm!sU$!#SYD4r3H!#5n%!#SYD4s3HHD!sS$!z4Ft3HPV!sS$t!sSEu2HW!sR$!#S7Ci4v2H!#6%$v!sREw3Hsp!sS$w!sS?!#:4$x2H!#6U$xi4y4HGR!vd%yi4z2MF!s2$z!tAE{3_H!#3?${!sSE|3_H!#3@$!#RtD4}3_H!#=T$!#RtC!y>E~3_H!#Pw$~!sSC!sL$c!syD502ZspB0150!sxG!#<Q~!#<Q0!#Z8&4~i512MP!tr$1!w6D522M!z#$52!tRG!v@-1!ul~!ulL!u:%33Hsc!u;$3!sS'!#7w:i544El!=^u$54i553Eh!s3%5!xjE63Ew!sS%6!sS=i573HS!z4$57i583HRZ!s3$8!t/E92HB!sR$9!u>+0!u>;:3Hwb!sS$:i5;3Hse!s3$;i5<3Hsn!s3$<i5=3Hsh!s3$=i5>3Hh!~N$5>i5?4Hs31!s4$?i5@3Hs2!s3$@i5A3Hs!tc$5Ai5B3Hml!s3$Bi5C3P1!}U$5Ci5D2P!~c$5Di5E3P!-V^$5Ei5F3HRG!s3$Fi5G4HSP!t%%Gi5H4HSPL!s4$Hi5I3HAF!s3$Ii5J3HDI!s3$Ji5K1T!s1$KpB012gi5L2m!t-%Li5M4reg!wP%Mo").
Qed.

End Walk.
End FXG.
