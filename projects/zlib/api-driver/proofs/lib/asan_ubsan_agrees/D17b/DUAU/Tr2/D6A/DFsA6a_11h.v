(*                         HELPER of D6A/DFsA6a_11 (its FILE was 193.5 s user in           's local round b2, 158.4 s on
   the     ; the FILE > 120 s helper split,                 ,            D6A/DFsA6a_11h                      , in
                 's DflA6a_2 / DflA6a_2h shape). This text is DFsA6a_11 (          's     edition, md5                                 )
   up to the Qed of its lemma il_blkL, byte for byte, except that every Lemma / Definition is `#[local]` (bodies
   byte-identical), and except the two lemmas this helper gives to DFsA6a_11:
   - ie_blkL_h: ie_blkL, the same statement and the same proof, word for word;
   - il_blkL_h: il_blkL with one new first premise (match_length - 1 <> 0); the proof is il_blkL's, word for word, with
     the case match_length - 1 = 0 closed by that premise (its walk stays in DFsA6a_11).
   DFsA6a_11 proves ie_blkL by ie_blkL_h and il_blkL's case match_length - 1 <> 0 by il_blkL_h; every name, statement and
   Definition body of DFsA6a_11 is unchanged (kernel compare against the edition above). *)
(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the insert loop (entry f + 0x6b8, turn f + 0x720, exit f + 0x858), made by                        from the ASan text D6A/DFsA6a_11.v and the path tool's EVENTS tables. The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition). What the both code changes (both-patched.dis l.108198-      , l.108402-      ): the cut points; THE ENTRY STORES sym_next INTO THE FRAME (the cell SP + 32) and the exit reads it back, so ie_blkL has the both head's shape (a new base memory, FRMSL / SPLL / HSPL2 given back, the cell) and ix_blkL takes the cell as a premise; the loop keeps hash_shift, window and window's complement in t0 / t2 / t3, s in t1, ins_h in a7, and reads hash_mask, head, prev, w_mask and match_length from the state each turn (no counter register); UBSan's checks (hash_shift <= 31, window / head / prev not null, no wrap, head / prev 2-aligned) close from the contract's ZRH6a facts. No contract is changed. The other comments are the ASan text's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_11h2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DFsA6a_11h () := KReplay.lz_vm "#%pBC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'!t,p:!v7&A6a4AF!u0y5FRMSL!t$w4SPL!t#x5HSPL2!t$w6MREGSL!|r25Logic2eq00C8!|j[PropExec4getrK!~FD!#3[=1Z!#3T-!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!#3sw?ds_match_length!t4y;ds_sym_next!t0y:!t0&end!yj83and00C56Stdlib6ZArith6BinInt1Z2le!xu@1!v6~trstart!tj>!sB=3sub!sC=po!yLz8ds_ins_hI!vS?0!tKy<ds_hash_mask!t1~ash_size!t1y9ds_w!u9~!t-%!u6}=!vA+hift!#5=^7BitsLib2BR!#9`m6Segs6a8s6a_segs!#A|xFd!}4=mul!wAy>ds_lit_buf!xN$!uPxRZ!zV~ind!#4Iz7ds_prev!t+}head!t+}strm!#AL9x00I!|v[4LibA5ExecF7mstepsF!#BBgmkst!}lu7s6a_rom!w,y@set!#A'0!#4l]6MemRel9!s7$_outK!#PE:4list02!#Pe;4prod00K!sFA1!t-B1!uCf4cell!#5/<add!tS<3nat!#G[3!sE21C>!yGl:!#Jo&1h3FXG4Walk7LKREGSL!t5~!t5%V!#L26!wW-bool00!wW_9!#Iy$Tac6reg_inK!t;A2!#<wf6BR_ou!#=j_8DSLayout;dsl_scalars!swh:dsl_arrays!~|l9TreeM!s0$tree_len!t{i9dsl_pendA!}Lf6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#N>7no!#5p<!#_7&2!vDf5cell!x+i8p!#@8r6ZIface7arr_len!s~xge!}pi6p!#A~$!srjhea!zyaZ!#3X&z!#3Xq6p_strm!tkh9zsl_inpu!#AKn<DeflBlkApi6a:zsl_outA!#c'o!#Io+6RZmisc!t&x3CST!v6{5rod!v1z3GDo!t#x<region_facts!z>h6zp_ou!#[v<6of_natC!#70;!#a<~:cs_out_!#N\{<cs_avail!#@Mc!vn'5zp_in!t|y8cs!#31s!yr,5dsh_K!t%x9dsh_flush!t,n!#q8,6dka_hiC;!t'h7!x8%A:HIGHMEM_LO!u,y!~+&s_amem!u3r8amem_rng!{<\3D6S3DS68ds6!#D$d!|-'8z!#Dv&!#s&mRtCellsA9rt_c!s0$!vlkShadowA4shz0!szr3shz!syj6StackA8stk_!tx$!vzi5AUB218Ck6aStmt<ck_tabs!t1o!{x24rwin!y0o!w2%E1<shbase!y4%!#K675proj1!xRr9!tE&ok!xXq6uar_on!~:]Lib4Step8rw!v2&!}Ev8A_UARGOTI!tv_5!ss$4cell00K!spk!#|yA7Z_to_bv!w}q5!v/$!w1w;rt_!sV$mem!t-w:rt_l!#9P$!|1r7A_SHGOT!s}wVAR!#7[rSHB!#cn<div!sC<4lxor!#~q?3!x#n7TrApi6a6ubt_S8!#D_xUBT_!#t}<6modulo!#?f_@DeflSlow6_1_free6wf_wsz!s{ulbs!s{q5wf_a!#Olx8apart_ijC4!wB&9micromega;ZifyClasses;rew_iff_rev!#;:2Peano2lt!siB5mkrelI!#kd?!$/K34Znat5Nat2Z6inj_lt!$5&72eq01!sb>9is_nonneg!ts69SatDivModCZ_mod!sP&!sW'!zS;>pow_po!t#'!#v67!$6j$!$1q<:pow!tgJdiv!tg1I!sW5:ZM!w@,!t8$!y>$!$D==!#qn$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKi!$5w3!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#qcA1!sxA=!sx0C!xo<4fin!#e1_:FillWinMem5apar!#[e,5Lists7ListDef3n!#{r]!#6U'!#`@%_free:zr_!#S=%!#CH@;bv_unsigned!#7+m!#ay0zrh_W!t+{6zrh_HD!t,~h_PV!t,{7!u4%2!t-~h_PV!$JJxI!#~M$!t%wH!t%%!#@Oshsz!t~n4DS6a=ds6a!$D]+!t+r;!t+$!#v-%!t&r?!t&$!$>l,!t-r:!t-$ins_h!t%s>!u1,mask!w<z!t&x9!u1%ead!t$yprev!t$sA!t$$!$7B/!#DB66eq_i!#=6-!#;-06Forall02I!#<D]6!$11$8sidecond!$2#`!st+c_deno!#oD_!$2s+3mkE!#rj;3app!t5i6NoVa!$&s`!ss,2F!$5hi3F0'K!xOo3!stf6!#AD$01!sr_!$[?,4expr0:!stp3!stp2!stp1!x@p5!stp1K!$oT?5Instr;branch_!sX$2!sXT5!sXT1!#ANv9sh_apartS!#R5?2!#QoE5!#OjD2!#OjH3!spE3!$MQ8or!#7d`!$e`-e!#_J<7div_mo!sG==mod_pos_boun!sMBneg!sM25!uh$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Qh?!#X?/!w[E5Psatz06!sOK2!tLN1!sRN3!tOK4!yW>3Pol!#W3E!sp&5!sOK7!|N@3!|NF8!sJF7!|OI!#Z,E!}dF7!t_F!uOG6!t9E4!~,85Fals!${_q!#mg$Sym6sh0_rd!$Xid3rdn!$FpC1!%%w:?!s<26BvBase=bytes_le_to_Z!#A~h=symex_read_le!#H>78!#H>$_r!#4a;9mod_small!#i9A9and_morph!sOB6eq_if!$Jl88!#je$f!t;C6mkapp2!sLB3in!#l&68ZifyInst7Inj_Z_Z!#kcDapp!#KZB1!#Jde9scs!#Jen=!tj%_of_rev!#m473and!u2a!t=,7pins_okI!#Dgn!#=vkvv!u\i8vb_go!#MMk8f!sup7rg!su$!#S$e!#La&!#R~f7flat_ok!#R3<s!#jJ`!u&'sok!t5@fst!#7AJ>Riscv!sE+8store_ok!woi>!#7D$!s{'!#;W2!#y/%e!#xEEe!#4nA7!#z>%!$#%<to_na!#3zi8!z?&!{6]!$o9,6acc_in!$fo~alk3FRf!t|g3!$CN^!sn-<rng_acc_litZ!ur~!ur&s!t1~Walk4FRs!~:`7!ys%F7accs!}7b!sr'8run_accs!#Slv5dfsCA!|^i;entry!%Cz$!uog<symexF!#{O%!#6pd9sym!%Eh%!#^Zp<!stp8!#;Wfs!wR$!$@m]!sr51I!wIp!#=Bf3run!%7f=N00!#~Q@5bv_eq!#>sfreg!~Nc!w5+_reg!#BBjchang!$qh`!st-sr_pi!$tG`!u\&5sr_i!#A}ginv!w?i4s_pc!snf9mem!#M1d!vF+_log!#Ua[7CatExec6wbytes!#UARZ_to_le_!sc%!#<j~lk:DI_st_topS!uedD!#w_$_!u61!#ZJm!$Ap'B!u+%!#x}/!vF~alk>AF_!x<%!vJ%!uLm!$Y,,9!t3+!{&`!${V$;sub_frang!suhA!su-_later!s{f@!s{/here!$E79x!#oSo!y^,7DI_eqst!#\Z8f_equal!%$'f@!s7$_out!xOm>!sz,refl!sxf:in!yHn@cell_write_other!}Y~Walk<!t>%o_offS!#U7;4and!%RX=leb!#Ur<orb!v6_<BuildTreeLibB!v<-same_at!#eX;tra!#>=g6s!%+T$!%:}~lk7not_zwL!u#_!#Hm,6szwrapC3!#E%$7tactics<!}T&_help!t9j<!t9%!#iE$!#ncD6!y]=o!$0Pj:!%=T$_sub".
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
#[local] Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
#[local] Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
#[local] Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
#[local] Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
#[local] Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
#[local] Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
#[local] Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
#[local] Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
#[local] Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
#[local] Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
#[local] Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
#[local] Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
#[local] Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
#[local] Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac plia := first [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LiaFastL.prune_arith_ctx; lia) | lia ].
Local Ltac div_lia0p :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; plia.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | plia | first [plia | rewrite ?Z.mod_small by lia; plia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | plia | div_lia0p].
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
#[local] Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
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


#[local] Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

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
(* the run opened: its six asserts left as goals 1-6, closed one goal per sentence *)
Local Ltac run_genF_open pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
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

#[local] Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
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
#[local] Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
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

#[local] Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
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

#[local] Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
#[local] Lemma DI_st_topS : forall m1 m X (a : Z) bs,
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
(* one store of di_fwd's walk: di_fwd_rec's own branch for the store M = wbytes M1 .., given DI for M1 *)
Local Ltac di_fwd_one M k :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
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
  end.
Local Ltac peel_wb M n := lazymatch n with Datatypes.O => constr:(M) | Datatypes.S ?n' => lazymatch M with wbytes ?M1 _ _ => peel_wb M1 n' end end.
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
(* one store of af_fwd_rec's walk, its two alternatives with the general store first *)
Local Ltac af_fwd_one_g M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2
              | pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2 ];
        clear H1
      end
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
#[local] Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
#[local] Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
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

(*       , the both image: the insert loop's fixed registers: HREGSL (s1, s2, s3, s4, s6, s9, s10, s11, sp), the
   shadow offsets s8 / s7 / s0 / s5 of &hash_mask / &head / &prev / &w_mask (IREGSL's; the loop's entry overwrites
   IREGSL's t2 / t3), and the shadow addresses (the base added) of strstart in a2, match_length in a5, ins_h in a6 *)
#[local] Definition LKREGSL (R : bvmap 5 word) : Prop :=
  HREGSL R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 140) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 88) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 160) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 128) / 2 ^ 3 + 2147450880).

(*       , the both image: the loop's values held in registers: t0 = hash_shift, t2 = window, t3 = window's
   complement (`not`: 2 ^ 64 - 1 - W, UBSan's no-wrap bound), a4 = sym_end (the exit's operand; sym_next waits in the
   frame cell SP + 32).  The both loop reads hash_mask, head, prev and w_mask from the state each turn *)
#[local] Definition LVREGSL (R : bvmap 5 word) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (se : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw W /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (18446744073709551615 - W)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se.

#[local] Lemma not_zwL : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor x (-1)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (18446744073709551615 - x).
Proof.
  intros x. apply zw_eqm. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.pred.
  replace (18446744073709551615 - x) with (- x + -1 + 1 * 2 ^ 64) by lia. rewrite Z_mod_plus_full. reflexivity.
Qed.
(* a register that holds a complement *)
Local Ltac reg_not HR :=
  let A := fresh "A" in
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A end;
  first [ apply not_zwL
        | apply zw_eqm; rewrite ?Z.mod_mod by lia; rewrite ?Z.lxor_m1_r; unfold Z.lnot, Z.pred;
          match goal with |- ?x mod ?k = ?y mod ?k =>
            replace y with (x + 1 * k) by lia; rewrite Z_mod_plus_full; reflexivity end ].

(*       , the both image: UBSan's checks leave side goals behind a run; they close from the contract's ZRH6a facts
   (HL: the three arrays' pointers are not null, head and prev are 2-aligned) *)
Local Ltac ub_facts :=
  pose proof (zrh_W _ _ _ _ _ _ _ HL) as ZW; pose proof (zrh_HD _ _ _ _ _ _ _ HL) as ZHD;
  pose proof (zrh_PV _ _ _ _ _ _ _ HL) as ZPV; pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as ZHD2;
  pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as ZPV2.
Local Ltac ub_side :=
  solve [ assumption | lia | zcond_close
        | change (2 ^ 1) with 2; rewrite Z.add_mod by lia; rewrite Z.mod_mul by lia;
          match goal with H : _ mod 2 = 0 |- _ => rewrite H end; reflexivity ].

(* the both MREGSL, match_length (a1, var 43), sym_next / sym_end (t1 / a4, vars 44 / 45) as pins: S = var 32,
   SP = var 33 *)
#[local] Definition EPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43%nat); (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44%nat); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45%nat)].

(* vars: 35 hash_shift, 36 W, 41 strstart, 42 ins_h (37 .. 40 are not read here) *)
(*       , the both image (EVENTS-<11-15 pc>         , 12 first reads): the shadow bytes of strstart and ins_h; strstart;
   hash_shift's shadow address (the cell SP + 136) and byte; ins_h; &hash_shift (SP + 144); hash_shift; &window's
   shadow offset (SP + 176) and that byte; &window (SP + 184); W *)
#[local] Definition ERDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 144)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat)].

(** * f + 0x6b8 -> f + 0x720: sym_next into the frame, match_length--, then the loop's registers *)
Lemma ie_blkL_h : forall regs (regs0 : bvmap 5 word) m1 m T,
  DI m1 m T -> AF m -> FRMSL m regs0 -> SPLL m -> HSPL2 m -> MREGSL regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T) ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T <= 258 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T < 2 ^ 31 - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h T < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask T = hs - 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask T = ws - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift T < 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T < 2 ^ 31 ->
  exists R m1' M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x6b8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x720)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_length T (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length T - 1)) /\ AF M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 320, 320)] m1 m1' /\ FRMSL M regs0 /\ SPLL M /\ HSPL2 M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP + 32) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_next T)
    /\ LKREGSL R /\ LVREGSL R T (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_sym_end T)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart T + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h T)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 7; 10; 11; 16; 17; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_11h ()) [] "#O&zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4p'5p'6g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006lS1Eg008NS1Ff2f1f0O<g009mS1G!s]:Q1EQ1Ff2O8g00;HS1H!s=$f3f5O3g00<bS1I!sb%5flush!sE%4O4g00>;S1J!sC%2sp!sX&?US1K!s;,9!s;$A0S1L!ux%AJS1Mf:g00BQS1NQ!w,$C4S1OQ11Q!w@%PO1S1Qg00CRS1Rg00CnS1SQ15Q1QO2dO3O2g00DQS1Tg00E[S1Uf6O1O1O3Q!t6$Q1Mf;Q!t+$Q1O!wt$1!ww+VO1S1WQ1RQ!sz&W!sz&Q!su$GAS1Xf7!su3<!su4!sx,YO1S1ZO1S1[!s}-[!s}0HcS1\f!xa$!v1$JDS1]g00J_S1^Q!ut&!sv&_Q1Uf9O1O2Q1^!s2&!tG-!yt$`!sQ%aO2O2Q1]Q1^g00K;S1bg00KYS1cf:O1!vG$M;S1dQ!s7%g00MWS1eg00N4S1f!s}'!tH&g!tX'1Q!uL%hO1S1iO1S1jO2S1k!sF$3O1O2S1l!tJ,Q!tE$NQS1mf;!u/%dQ!s2%Q1k!sN%Lg00P0S1ng00PNS1of<O1Q!tY$R1S!zY$ds!u_&!t0&q!wH&ng00STS1rf=!sY'U4S1s!sY6tO3!ta/VTS1uf>!ta+!s2$!sV$!}_$v!u90Q1Xf?!sQ+!s2$!u4+!sI+\f@!sI+!s2$!sI&f@Q!}`H!}%&CfBfAO<Q!xs$X8S1wg00Y?S1x!wY'!s%21!s/-!s%52Q!{>%yO1S1z!y|$!s$+S1{!s71!s;%|!t7:!t1%{O1S1}!s\5~!tm=!sT520g00ZZ!v$=O6S21!vM1g00\2S22g00\OS23!xR/7O1S24O2S25fCfBO;!v]%^4S26!wAMDfCg00_LS27fB!{y$`lS28!s2&bJS29!s2&chS2:fBO1O?!xp$LQ1nQ1sfBO1Q!z<+!z/&!sB%p!sB%p!sB-!s?$23!s?$!uE+O3O2O2!}U$eFS2;Q!#8s$2;Q1BQ1B!s/,!uW$e`S2<Q1xp,3RNGg00fnS2=p,2fxfJQ1NQ1<!w]-1!s+'1!yL1!sD8!vq$>O1S2?!wy%@!x-/A!xA3O1S2BQ1RO3S2CfGg00h5S2DO5Q!t^'2!t^71!tF0!s}9E!s}&Ff0Q2DO5S2GO4!vy$!|eN1f0g00iOS2HfFQ1eQ1UfF!#3$-O2!}'$Q!#;YB0O8S2I!wE%k6S2Jg00lCS2Kg00lcS2!x]%nO2S2Mg00mCS2N!s9%Q1e!so&!|784O1S2OO1S2PO1S2QO1S2RO1S2S!u}%TO2S2UQ2TO4g00mcS2VQ2MO1S2WO3S2XfHf!z1'!#=C%0fI!s7&!#=A50O4S2Y!sD$!#=B,0O3S2Z!uT%nCS2[Q1x!vX$oKS2\Q2UQ1vO2S2]g00ohS2^Q!s%7g010GS2_!u/%`O1S2aO1S2bO1S2cO1S2dO1S2eO1S2fQ1XfFO1O5!tD$10fS2gf2O1!s5%2MS2hf2fFQ1\!sM$!|c+=Q1M!yk&5Q1W!y;&iO2S2jQ1TQ2\Q1c!xR2!se<!#:{$8O1S2kO1!sr&lO2S2mQ1TQ1m!tJ$!se$6Q15O1S2nQ1Lg0144S2og014TS2pf0Q2KQ2n!s}-!xE$q!sx&r!sE&2i!sN4YO1S2s!sN&t!sE32O!td&!s?1Q!sV&u!su49O1S2v!sE&w!tE'l!sN42Q1ZO1S2xO1S2y!sV&zQ2VQ2nO1O3!s$1S2{O2g015aS2|O3S2}!vj,4f1O2S2~Q1MfL!s2$30O3!#F=$i201rpB1120!#55$!s$5i211MpB0121O2i223m1'!s5$!sB$31R!s3$3O2f0Q1wQ1xQ1|Q1~Q20Q!#8x2Q25fEfDO;Q1]Q!#8ONGfFQ27fEO1Q28!s,%9!s,%:fE!#8;3E!#8;=E!#8;:E!#8;6!tvSHfGQ27!{B$28!s,%9!s,%:!zf$!tv1F!tv>F!tv;F!tv5Q!#:+?Q!#:#,!#8B'NQ2CfKQ!#8V$!#7\XQ2HfJ!#7W%J!#7W62I!s+$JQ2X!z6$!#5Y1M!s7%!#5A$2Z!s+$!#5+$Q2]Q!#4,$J!#4,%Q!#4$'Q2hf2fJQ1\!sC$!#3<,!#3c-J!#3c<!#3>'J!#3>%2nQ!|<+!|3%Pf1O2!|0'!|'A!{~'!{w'!{r-!yNOJfIQ27fH!yN%!s,$9!s,%:fH!yN4I!yN>I!yN;I!yN6!s{/J!s{>J!s{;J!s{3!zIVRQ2CfO!zIdN!zI&N!zICP!zI5Q!zIFN!zI:NQ1\!sC$!zI:N!zIFN!zI<T!zIh!xS+L!xS>M!xS;M!xS4!s]/N!s];N!s]1!y0VVQ2CfS!y0dR!y0&R!y0CT!y05U!y0FR!y0:RQ1\!sC$!y0:R!y0FR!y0<X!y0opfP!x5;Q!x51g016A!#={CSfRf=!#S2%17LS31!sY/fS!sR'fRO8!sK%8]S32Q1x!sB%fR!x\$g019mS33!vI%]g01;JS34!sM'p!sM&!x,$!tT&fS!vf$g01<YS35!su%g01=cS36!w%%35fSg01?1S37p,1pO1Q25O3Q1=g01@DS38!ut$A!sw&0O1g01@]S39Q1@O1S3:O3O1S3;Q!sP'fUf1O1Q!s?%!#B7&41x!w]$4!wS1!tP$!v,1T!v,+S!v,$Q!v$%!s=$fS!uY%33fS!yr%!uv%T!sV&!uv4T!u[+!sf$Q!ul-TQ!ug3Q!u;/V!u;4!u65!}|V[Q2CfX!}|dW!}|&W!}|CY!}|5Z!}|FW!}|:WQ1\!sC$!}|:W!}|FW!}|<]!}|h!yf2V!yf+U!yf/W!yf$V!yf+V!yf/W!sV$V!yf5W!yU+W!yf3W!yfAY!yfG!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!{RV_Q2Cf\!{Rd[!{R&[!{RC]!{R5^!{RF[!{R:[Q1\!sC$!{R:[!{RF[!{R<a!{Ri!yD$Z!yD$Y!yD+Z!yD/[!yD$Z!yD5[!y3+[!yD3[!yDA]!yDE!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!zsVcQ2Cf`!zsd_!zs&_!zsCa!zs5b!zsF_!zs:_Q1\!sC$!zs:_!zsF_!zs<e!zsi3f]!y//_!y/$^!y/5_!xv+_!y/3_!y/Aa!y/C!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!zRVgQ2Cfd!zRdc!zR&c!zRCe!zR5f!zRFc!zR:cQ1\!sC$!zR:c!zRFc!zR<i!zRi!x{$b!x{$a!x{5c!xj+c!x{3c!x{Ae!x{A!t62d!s}+d!t63d!t6Af!t6>!z1VkQ2Cfh!z1dg!z1&g!z1Ci!z15j!z1Fg!z1:gQ1\!sC$!z1:g!z1Fg!z1<m!#^Qh!xf-f!xU+g!xf3g!xfAi!xf?!sh%h!sy3h!syAj!sy<!y_VoQ2Cfl!y_dk!y_&k!y_Cm!y_5n!y_Fk!y_:kQ1\!sC$!y_:k!y_Fk!y_<q!#4jh5fj!xQ3k!xQAm!xQ=!sf%l!sfAn!sf:!y7VsQ2Cfp!y7do!y7&o!y7Cq!y75r!y7Fo!y7:oQ1\!sC$!y7:o!y7Fo!y7<u!y7kn!x>Aq!x>:fV!#l$OqfpQ27!uj$28!s,%9!s,%:!u[$?!#\{$A?S3<Q1xfqg01BHS3=!ti&!vG&Q2^Q2_O1g01CVS3>Q1nQ27fpO1O2g01DnS3?!s:/O7!zt$!sy+FFS3@!sy'gQ2`Q!sj&8!sV%Q!se&8!se9GRS3A!se79!se19!se-g01H^S3B!sj'IoS3C!sj%!vI&1SQ2:!sX$6!sV%K;S3D!sV$!sH$!sD'4!sD%LJS3E!sA23!sA%MmS3F!w[Mrfq!sg'<g01OIS3G!sK$!v^&!u~&!uF&!sQ'5!yr/!~5VxQ2Cfu!~5dt!~5&t!~5Cv!~55w!~5Ft!~5:tQ1\!sC$!~5:t!~5Ft!~5<z!~5i!zp$sQ!|M;!zu'7fr!zu/!s5&!{\/tQ!|>;s!|>1s!s`6!|9:!s`09!s`0B!s`&!|/7s!|/&Q!|&%t!{g+s!|&&Q3E!s<2!#;:$!{xNuft!sb'<Q!{s-s!{s%!s,$!u$$!sL'!{s1!us+u!vU<t!vU1t!vU3u!vU<!s`09!s`0B!s`&!vU7t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'!vU-!#3HU|Q2Cfy!#3Hcx!#3H%x!#3HBz!#3H4{!#3HEx!#3H9xQ1\!sC$!#3H9x!#3HEx!#3H;~!#3Hmw!{,<v!{,1v!{,3x!{,<w!{,1w!{,3x!{,9w!{,1x!zo+w!{,-!s<1!{,Tyfx!sb'!{,0w!{,%!s,$!u$$!sL'!{,/!uq+y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'!uq+!}vUp+01AQ2Cf}!}yd|!}y&|!}yC~!}y4p+01@!}|F|!}|:|Q1\!sC$!}|:|!}|F|!}|;p+01C!~#n{!zR<z!zR1z!zR3|!zR9{!zR1|!z<+{!zR-!s<1!zRT}f|!sb'!zR0{!zR%!s,$9!s,%!sL%!zR,!u5+}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$9!s,%!sL%!u5&!|_YEQ2Cp+01B!|bc!}T%!|e$!s1$!|hB!zh'!|k5D!|kE!t/&!|n7!tU&\!sI'!|t9!tp5!|w8!sk'!|z<G!|ziBQ1!wS$@!z49~!z40!tc$!yy'!#4<$!z:+!sB8!z@S!x}$!vf%!sk,!zI/!s:&Q28!s0+9!s0+!sX+5!|b-!u-'B!tj/A!u-1!sB4!u-W!{2'!sk+!u-3A!u-+A!u-+A!u-+A!u-'!|[YI!|[&F!|[gE!|[,E!|[FG!|[8H!|[IE!|[=E!|[&E!|[@E!|[IE!|[?K!|[i!z&'D!yf/C!z&1E!sB/D!z&Z!s'$E!sk-!z&3D!z&+D!z&+D!z&+D!z&+!te+F!te/E!teZG!sp$!sk-!te3E!te+E!te+E!te+!xy$!{g[M!{g&J!{ggI!{g,I!{gFK!{g8L!{gII!{g=I!{g&I!{g@I!{gII!{g?O!{gi!ya$H!ya/G!yaZJ!uv%!sk%H!ya6H!ya+H!ya+H!ya+H!ya&!tGUK!tL$!sm&I!tG6I!tG+I!tG+I!tG+!x<%!{$XQ!{$&N!{$gM!{$,M!{$FO!{$8P!{$IM!{$=M!{$&M!{$@M!{$IM!{$?S!{$i!yCQ!tH$L!xi&K!yC$1]g01PbS3H!uP+]!sz&!s6+Q2Jg01R@S3I!t1@!t#&LO1O!z/$N!si%!|^%5!v~&!$n`&EO2S3JQ1EO!#ox2p!xO&!$'A=!{I1M!{I+M!{I+M!{I+M!{I]U!{I&R!{IgQ!{I,Q!{IFS!{I8T!{IIQ!{I=Q!{I&Q!{I@Q!{IIQ!{I?W!{Ie!sb%f0Q!z]%O!z]2P!z]'Q!zXIO!zX'Qp!#35+!zX%PQ!zK=R!$2fB!t`,Q!t`RP!t`'R!sd%!t`-Q!t`>S!$,P>!|'1Q!|'+Q!|'+Q!|'+Q!|']Y!|'&V!|'gU!|',U!|'FW!|'8X!|'IU!|'=U!|'&U!|'@U!|'IU!|'?[!|'m!z<,S!z<RS!z<'!w?$T!z</T!z<>V!$4fA!tNLT!tN'V!vN%!tN-U!tN>W!$/h<!{b1U!{b+U!{b+U!{b+U!{b]]!{b&Z!{bgY!{b,Y!{bF[!{b8\!{bIY!{b=Y!{b&Y!{b@Y!{bIY!{b?_!#8gm!z&LV!z&'!#3G$!z&/X!z&>Z!$6lA!vX%!sf=[!$6l:!zh1Y!zh+Y!zh+Y!zh+Y!zh]a!zh&^!zhg]!zh,]!zhF_!zh8`!zhI]!zh=]!zh&]!zh@]!zhI]!zh?c!#@Qn!yB$[!yB>^!yBI\!yB+\!yB+\!yB+\O1O5g01SY!xPC!%6j'ra!#JF-,2HH!x=%1!%Dh$E!sD$O2Q1^!sN&fQ!%H=+iO1S3KO1S3LO2S3MO2S3NO2S3O!si-bp,1SO2S3PQ1^Q2!$[r$1!%9[11!s+1PO1S3QO1S3!$sB$!s$-S3!ss$TQ!t=%UO2S3V!t='dQ1b!$0f'O2S3W!tB%!$0z+22!u6$s!u~$!sJ%XO2!ss&YO2S3Z!u2/!#}9'O2S3[!ss'!#}M&!sa-\O2S3]!sa1A!sa,^!sa'A!tV1p!tV-_!ss+`O2S3a!ss1!$>E%!wQ$!sp$!$>V,!s^%O2S3b!s[1C!s[3!s7&!wF,2xO1S3cO1S3dO1S3e!ss-f!ss/g01U;S3g!y\$!sy/!s8'Q2\g01VGS3hg01VgS3iQ1ng01WGQ2:!u^'!u`$jO1S3kg01Xh!sA/S3lO2S3mO2S3n!tT+o!tQ/ZKS3p!tQ-d!tQ$!s8'!#vw$g01[V!tA3qO2S3r!s{+sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3z!#85%OQ3z!#6~Xf!#6~%c!#6~fb!#6~+b!#6~Ed!#6~7e!#6~Hb!#6~<b!#6~%b!#6~?b!#6~Hb!#6~>h!#Xth!x,$1]Q3VQ3y!x6Yj!x6&g!x6gf!x6,f!x6Fh!x68i!x6If!x6=f!x6&f!x6@f!x6If!x6?l!x6i!x,$1]Q3ZQ3x!x6Yn!x6&k!x6gj!x6,j!x6Fl!x68m!x6Ij!x6=j!x6&j!x6@j!x6Ij!x6>20!x6i!x,$1]Q3]Q3w!x6X22!x6&o!x6gn!x6,n!x6E!u|$!x6421!x6In!x6=n!x6&n!x6@n!x6In!x6?4!x6i!x,$1]Q3aQ3v!x6Y6!x6%23!x6f22!x6+22!x6F4!x685!x6H22!x6<22!x6%22!x6?!tp2!x6;!sk$!x6<8!x6i!x,$1]Q3bQ3u!x6Y:!x6&7!x6g6!x6,6!x6F8!x689!x6I6!x6=6!x6&6!x6@6!x6I6!x6?<!x6i!x,$1]Q3fQ3t!x6Y>!x6&;!x6g:!x6,:!x6F<!x68=!x6I:!x6=:!x6&:!x6@:!x6I:!x6?@!x6i!x,$1]Q3oQ3s!x6YB!x6&?!x6g>!x6,>!x6F@!x68A!x6I>!x6=>!x6&>!x6@>!x6I>!x6?D!x6ioQ3sg01]5p!#Z%c!%wh$F!#Sy$1FQ1EO2O2g01^P!t'i!sN'O2S3{Q1^!s6'Q2qO2S3|!t;$_o!t;]A!t;'g01aLS3}Q3J!#\C9!#[=$~O1S40O2S41O2S4!ue%bf!tPT2\Q2!y6%!#X?$;O1S43O1S44!s9'!s%:2>O1S45O1S46O1S47O1S48O1S49!#\{,4:O2O2S4;Q2T!u_&S4<!$&8$dIS4=!$%''4;O2S4>!s-&?Q1]Q4=p!%NV$eaS4@O2S4A!s=%!#]E+3XO2S4B!s='!#\g-S4C!s='!#\C&3_O2S4D!s='!#[h-S4E!s='!#[J%g01fkS4FO2S4G!s?$!#Zh'3mO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4O!sz$?Q4N!#4XXJ!#4X%G!#4XV!w;$!#4X,F!#4X+!%v:Q!sp%0O8S4PQ!#4|-H!#4|7I!#4|HF!#4|<F!#4|%F!#4|?F!#4|HF!#4|>L!#4|g!xQ%1]Q4AQ4M!xZYN!xZ&K!xZgJ!xZ,!%k=7!x62L!x68M!x6IJ!x6=J!x6&J!x6@J!x6IJ!x6?!%kUh!x,%1]Q4BQ4L!x6YR!x6&O!x6gN!x6,N!x6FP!x68Q!x6IN!x6=N!x6&N!x6@N!x6IN!x6?!%iBh!x,%1]Q4CQ4K!x6YV!x6&S!x6gR!x6,R!x6FT!x68U!x6IR!x6=R!x6&R!x6@R!x6IR!x6?!%hHh!x,%1]Q4DQ4J!x6YZ!x6&W!x6gV!x6,V!x6FX!x68Y!x6IV!x6=V!x6&V!x6@V!x6IV!x6?\!x6i!x,$1]Q4EQ4I!x6Y^!x6&[!x6gZ!x6,Z!x6F\!x68]!x6IZ!x6=Z!x6&Z!x6@Z!x6IZ!x6?`!x6i!x,$1]Q4GQ4H!x6Yb!x6&_!x6g^!x6,^!x6F`!x68a!x6I^!x6=^!x6&^!x6@^!x6I^!x6?d!x6iGQ4!v^$\!#IlB!wp$!%v~&h9S4Q!vf$!uu$g01iWS4RQ1!xG$!%[V$4@!x>%!s=,!#Nl/!sB4@!sB>!#Nv,!sB4!#N{,!sB4!$'L&4F!yr&!&B_$^!#O%+f1O2S4S!$'&$f2!s5%TQ3nO2S4U!$/O$f2O2S4Vg01jkS4W!t,&ef4f3O4!wG%S4X!wP+000i254len'!w^$5i262P!s2%!%@i%l>S4Y!tu+2UQ1e!w+%O2S4!%hY$g01mUS4[!w+,!u4-p!u40\Q1^Q4TQ3rO2S4]Q!tZ1!tR%!tL/o8S4^!wX5!zD$!s?+!%G40!s?-!#R[-3!$2h&qO2S4_!sK&a!$,?-q!zb'!z\;!$f[Y2g!#3E%d!#3Efc!#3E+c!#3EEe!#3E7f!#3EHc!#3E<c!#3E%c!#3E?c!#3EHc!#3E>!%aLh!~c%b!u;%!}/+c!~^9c!~^>c!~^>c!~^>c!~^>c!~^;4SQ4UQ4VQ!~&+h!~&1`!|N>Q!}o+cQ2UQ!}d&Q!}_%c!}_/4\Q4]Q!ssB^!v853!s?0!}>9c!}>3!}3+d!}3S!vQ/d!x$9d!x$>d!x$>d!x$>d!x$>d!x$Mi!x$1a!x$Hd!x$5d!x$6a!x$Ed!x$;d!x$;d!x$<e!x$P!#63Xk!#63%h!#63fg!#63+g!#63Ei!#637j!#63Hg!#63<g!#63%g!#63?g!#63Hg!#63>!%iNh!{M+f!||9g!||>g!||>g!||>g!||>g!||Ml!||1b!||Hg!||5g!||6b!||Eg!||;g!||;g!||<h!||Q!vO/h!wg>h!wg>h!wg>h!wg>h!wgMm!wg1c!wgHh!wg5h!wg6c!wgEh!wg;h!wg;h!wg<i!wgN!#5cXo!#5c%l!#5cfk!#5c+k!#5cEm!#5c7n!#5cHk!#5c<k!#5c%k!#5c?k!#5cHk!#5c=31!#5cpj!|c>k!|c>k!|c>k!|c>k!|cL30!|c1d!|cHk!|c5k!|c6d!|cEk!|c;k!|c;k!|c<l!|cO!vM/l!wI>l!wI>l!wI>l!wIM1!wI1e!wIHl!wI5l!wI6e!wIEl!wI;l!wI;l!wI<m!wIL!#5+W33!#5+$30!#5+fo!#5++o!#5+D!~r$!#5+332!#5+Ho!#5+<o!#5+%o!#5+?o!#5+Ho!#5+>5!#5+pn!|E>o!|E>o!|E>o!|EM4!|E1f!|EHo!|E5o!|E6f!|EEo!|E;o!|E;o!|E;30!|EM!vK-30!w'=30!w'=30!w'M5!w'1g!w'G30!w'430!w'6g!w'D30!w':!uU2!s?1!w':1!w'J!#4HX7!#4H%4!#4He33!#4H'33!#4HE5!#4H76!#4HG33!#4H;33!#4H$!sI$!#4H;!tp2!#4H:!sk$!#4H;9!#4Ho32!|#>3!|#>3!|#M8!|#1h!|#H3!|#53!|#6h!|#E3!|#;3!|#;3!|#<4!|#K!vI/4!ve>4!veM9!ve1i!veH4!ve54!ve6i!veE4!ve;4!ve;4!ve<5!veH!#3dX;!#3d%8!#3df7!#3d+7!#3dE9!#3d7:!#3dH7!#3d<7!#3d%7!#3d?7!#3dH7!#3d>=!#3dp6!{a>7!{aM<!{a1j!{aH7!{a57!{a6j!{aE7!{a;7!{a;7!{a<8!{aI!vG/8!vGM=!vG1k!vGH8!vG58!vG6k!vGE8!vG;8!vG;8!vG<9!vGF!#3$X?!#3$%<!#3$f;!#3$+;!#3$E=!#3$7>!#3$H;!#3$<;!#3$%;!#3$?;!#3$H;!#3$>A!#3$p:!{CM@!{C1l!{CH;!{C5;!{C6l!{CE;!{C;;!{C;;!{C<<!{CFg020S!#5W&g0224g022O!s8'O2Q1]g023h!s835=!s\-6HQ2Kg027eS4mg028og02:9Q1<g02:_O2O1Q2VQ4mO1O3!vD$g02<3!sw%1g02=S!s2&!td%fIO3!zl&[!t5-?2S4nQ2fg02@IS4oO5!sF-Q4o!sA%A`S4p!%dk&!sF+=Q!sa$Q!s\1=!s\%Q4pO!%B,X3D!~F&A!~Fg@!~F,@!~FFB!~F8C!~FI@!~F=@!~F&@!~F@@!~FI@!~F?F!~Fh!x=+?!xS8@!xS-p!yA$!'Pk5!x2$!x&%!s_+BQ!'PN%OQ2RO1S4qO2S4rQ2f!$e2'5!sW;!$bQ+?O!$b4%sO1S4tO2S4u!si$1S!seC!%@w$S4vO1S4wO2S4xQ2f!%Ae7yO1S4!s'$zO1S4{O1S4|O2S4}!t3:44O2S4~!sv;2!%BN$50!tP$5!u9%52O2S53!u,=3cO1S54O2S55!t$44{!sk%6O2S57!sk=47O1S58O2S59!sk-!vY$5:!s^>yO1S5;O2S5<!{N$O!'ZN,!s%g3K!x9%!s$1S5=!s=7!sI1>O1S5?!yEF11Q2OO1S5!']R'S5AO2S5B!wp81Q!wh%!s$$2S5C!v=>8O1S5DO2S5E!sr-!s8%F!s^:2vO2S5G!sV$s!u5>!t&$HO2S5I!wA$_!sR=2SO1S5JO2S5K!tV%g02C3S5LQ5C!$mL&_O2S5MO2S5N!zV4!s%C!wVAS5O!s,%PO2S5Q!}xGk!s`'RO1S5SO2S5T!u0%Q5LQ5FQ!tx%UQ!sz%V!sz:3eO2S5W!x6:!s+&VO1S5XO1S5YO!xF-Z!yQGhO1S5[O1S5\O1S5]O1S5^O2S5_!#;`$CPS5`Q5Zg02CnS5a!#7b%S5b!yL>zO1S5cO2S5d!#32:!u3$2@O1S5e!w1-2S5f!u,>;O1S5gO2S5hQ2fQ5`Q5fQ!tc-i!uiG!'m5'S5jO2S5k!v|;!tr$4vO1S5l!tr1m!t6F!wS%S5n!s,%oO2S5p!#69<!t13q!t1=5nO1S5rO2S5s!#72=1!u2$!s|1t!s|:4|O2S5u!~B/!xt$v!tT>!uM$wO2S5!#9X-!zp%y!#<;-!~#/QO1S5zO2S5{!#7N-qO2S5|!&Y^0!s$A!#BYX!&8A%3F!#BYf!&8A+3E!#BYE!&8A73!&8AH3!&8A<3!&8A%3!&8A?3!&8AH3!&8A>3K!#BYpDQ!#AO>EQ!#A&:EQ!#@b$!#@63EQ!#@'$!#?U3EQ!#?B$!#?%3EQ!#>n$!#>b3EQ!#>O$!#<o3EQ!#<E$!#;}3EQ!#;j$!#;^3EQ!#;S9EQ!#;@9EQ!#;,$!#9a3EQ!#9<$!#8~3EQ!#8s$!#8C3EQ5_!s?$b!s?5d!s?$f!s?5!#6[$i!s?5k!s?$m!s?5p!s?$q!s?5s!s?$t!s?5u!s?$v!s?5!xI$!#3G0EQ!#34$!#3$Q!t#/F!yd<F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd;F!yd8F!ydV!#9dX!&B>%3J!#9df!&B>+3I!#9dE!&B>73!&B>H3!&B><3!&B>%3!&B>?3!&B>H3!&B>>3O!#9dpH!~`<I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`;I!~`8I!~`W!s}/J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH;J!yH8J!yHT!#9$X!&L>%3N!#9$f!&L>+3M!#9$E!&L>73!&L>H3!&L><3!&L>%3!&L>?3!&L>H3!&L>>3S!#9$pL!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D;M!~D8M!~DU!s{/N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,;N!y,8N!y,R!#8IX!&U>%3R!#8If!&U>+3Q!#8IE!&U>73!&U>H3!&U><3!&U>%3!&U>?3!&U>H3!&U>>3W!#8IpP!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%;Q!~%8Q!~%S!sy/R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj;R!xj8R!xjP!#7kX!&\~%3V!#7kf!&\~+3U!#7kE!&\~73!&\~H3!&\~<3!&\~%3!&\~?3!&\~H3!&\~>3[!#7kpT!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f;U!}f8U!}fQ!sw/V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO;V!xO8V!xON!#75X!&dQ%3Z!#75f!&dQ+3Y!#75E!&dQ73!&dQH3!&dQ<3!&dQ%3!&dQ?3!&dQH3!&dQ>3_!#75pX!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K;Y!}K8Y!}KO!su/Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x4;Z!x48Z!x4L!#6WX!&l@%3^!#6Wf!&l@+3]!#6WE!&l@73!&l@H3!&l@<3!&l@%3!&l@?3!&l@H3!&l@>3c!#6Wp\!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}0;]!}08]!}0M!ss/^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq;^!wq8^!wqJ!#5yXe!#5y%b!#5yfa!#5y+a!#5yEc!#5y7d!#5yHa!#5y<a!#5y%a!#5y?a!#5yHa!#5y>g!#5yp`!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m;a!|m8a!|mK!sq/b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV;b!wV8b!wVH!#5CXi!#5C%f!#5Cfe!#5C+e!#5CEg!#5C7h!#5CHe!#5C<e!#5C%e!#5C?e!#5CHe!#5C>k!#5Cpd!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R;e!|R8e!|RI!so/f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;;f!w;8f!w;F!#4eXm!#4e%j!#4efi!#4e+i!#4eEk!#4e7l!#4eHi!#4e<i!#4e%i!#4e?i!#4eHi!#4e>o!#4eph!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|7;i!|78i!|7G!sm/j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx;j!vx8j!vxD!#4/W41!#4/%n!#4/fm!#4/+m!#4/Eo!#4/640!#4/Hm!#4/<m!#4/%m!#4/?m!#4/Hm!#4/=43!#4/pl!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t;m!{t8m!{tE!sk/n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v];n!v]8n!v]B!#3QX5!#3Q$42!#3Qe41!#3Q'41!#3QD!}?$!#3Q44!#3QG41!#3Q;41!#3Q$!sI$!#3Q;!tp2!#3Q:!sk$!#3Q;7!#3Qo40!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y:41!{Y741!{YC!si/2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB;2!vB82!vB@!~sY9!~s&6!~sg5!~s,5!~sF7!~s88!~sI5!~s=5!~s&5!~s@5!~sI5!~s?;!~sq4!{>;5!{>;5!{>;5!{>;5!{>;5!{>;5!{>;5!{>;5!{>;5!{>85!{>A!sg/6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#;6!v#86!v#>!~=Y=!~=&:!~=g9!~=,9!~=F;!~=8<!~=I9!~==9!~=&9!~=@9!~=I9!~=??!~=q8!z{;9!z{;9!z{;9!z{;9!z{;9!z{;9!z{;9!z{;9!z{89!z{?!se/:!ud;:!ud;:!ud;:!ud;:!ud;:!ud;:!ud;:!ud8:!ud<!}_YA!}_&>!}_g=!}_,=!}_F?!}_8@!}_I=!}_==!}_&=!}_@=!}_I=!}_?C!}_q<!z`;=!z`;=!z`;=!z`;=!z`;=!z`;=!z`;=!z`8=!z`=!sc/>!uI;>!uI;>!uI;>!uI;>!uI;>!uI;>!uI8>!uI:!}%Y!+hy%4B!}%g!+hy+4A!}%F!+hy74!+hyH4!+hy<4!+hy%4!+hy?4!+hyH4!+hy>4G!}%q@!zE;A!zE;A!zE;A!zE;A!zE;A!zE;A!zE8A!zE;!sa/B!u-;B!u-;B!u-;B!u-;B!u-;B!u-8B!u-8!|KY!%WN%4!%WNf4!%WN+4!%WNE4!%WN74!%WNH4!%WN<4!%WN%4!%WN?4!%WNH4!%WN>4!%WNp4D!z&;!%Rp:4!%Rp:4!%Rp:4!%Rp:4!%Rp74!%Rp8!s_0!%Mw:4!%Mw:4!%Mw:4!%Mw:4!%Mw74!%Mw6!{mY!%MW%4!%MWf4!%MW+4!%MWE4!%MW74!%MWH4!%MW<4!%MW%4!%MW?4!%MWH4!%MW>4!%MWp4H!yg;!%H~:4!%H~:4!%H~:4!%H~74!%H~6!s]0!%D-:4!%D-:4!%D-:4!%D-74!%D-4!{7Y!%Cf%4!%Cff4!%Cf+4!%CfE4!%Cf74!%CfH4!%Cf<4!%Cf%4!%Cf?4!%CfH4!%Cf>4!%Cfp4L!yL;!%?6:4!%?6:4!%?674!%?64!s[0!%:>:4!%:>:4!%:>74!%:>2!zYY!%9v%4!%9vf4!%9v+4!%9vE4!%9v74!%9vH4!%9v<4!%9v%4!%9v?4!%9vH4!%9v>4!%9vp4P!y1;!%5F:4!%5F74!%5F2!sY0!%0N:4!%0N74!%0N0!y{Y!%0-%4!%0-f4!%0-+4!%0-E4!%0-74!%0-H4!%0-<4!%0-%4!%0-?4!%0-H4!%0->4!%0-p4T!xn;!%'V74!%'V0!sW0!$~^74!$~^-!yEY!$~>%4!$~>f4!$~>+4!$~>E4!$~>74!$~>H4!$~><4!$~>%4!$~>?4!$~>H4!$~>>4!$~>p4X!xS8!$yf-g02DL!wU'g02E!'|VT!w{$!+#=%O!-z\'2GAS5}p,1SQ!&8@$~Q1bO3g02Ga!sp&3HWF!zT%1!-~N$2Q12Q43O1S60O1S61O1S62!+Yh/63!sS$!s8'!s],!s%/6!$-6$!se$4!s,%5O1S66O2S67O2g02I6!tS;3O!-Nn-!+U~$!-w9+fQ1g!&;5$68O!&M0$JK!sq8bQ3l!se%3l!&:N&!s^$9O2S6:!sa$K_!w4^Q2_!,pD+2M=S6;g02MhS6<!sA-!tQ%1b!zY,S6=g02N@S6>g02NeS6?Q1nQ6<Q3hQ1dg02ODS6@Q2_Q1bg02OfS6AQ1nQ1bO2S6B!,h:'!vL'!sD&!t-,CO<g02P@Q3jO1S6D!v-'kO2S6Eg02PeS6F!y2,6GQ!+`p$1b!s7$!s1'~O2S6H!{s+000S6Ig02QVS6J!&>?'6K!uX'gO2S6L!+/[&_!uq+5MO2S6M!so1N!sN'!s\$Og02R>S6Pg02RZS6Q!t,%f1O3pB0000i272Ha!|s$7S6RQ6OQ6!u&+!t-$S!}l-7S6TQ!tr%3LO2S6UQ!tg+3L!tg+3MO2!td1V!t#&!tO%3L!tO,!tI'W!tI0!sh0!sF$X!tF&!z'%Y!tF,1v!tF+69!tF3Z!tF01v!tF5[!tF0!sh0!sF$\!tF&40O2S6]!tF,40!tF+41!tF3^!tF040!tF5_!tF0!sh0!sF$`!tF&!}K%a!tF,2!uf-8!tF3b!tF02!uf6c!uf18!tF3d!w-'jO2S6e!w--j!}&,k!tF3f!w-1j!tF5g!tF0!sh0!sF$hg02S>S6i!&E%'6j!zF'FO2S6kQ6S!s7'U!tN3lQ6iQ5C!s_&m!sN'CO2!s\-N!s\3nQ2Vg02SoS6oO1g02T[S6pQ!s3&U;S6qQ1n!s3%YS6r!s3'V7S6sg02V[S6t!s;'WFS6ug02WeS6vQ6vg02XES6wg02XeS6x!#95$YPS6y!#3|+zg02Z3S6{Q!s<&!#3t+|O4g02ZZS6}O7g02[:Q!t;&Q6wO2S6~g02[\f0f2Q6AQ2og02\NS70O2S71Q1L!s9&nf0f2O2Q70O3dg02]Z!tM%f1O3O4S72i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q6=f0i2;7__arith!s<$;i2<8__sat209!s8$<i2=!s8&10!s8$=i2>!s8'1!s8$>i2?!s8'2!s8$?i2@!s8'3!s8$@i2A!s8'4!s8$Ai2B!s8'5!s8$Bi2C!s8'6!s8$Ci2D!s8'7!s8$Di2E!s8'8!s8$Ei2F!s8'!u&%Fi2G!s8&2!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K4cstr!s4$KO4Q6;Q6<!#9X'2^Q2fO1S73!|a&!#9h%1O!+<R$74O2S75Q6>Q!#:c0Q6@!#:E4CQ73Q74!#:N%74O2O<Q6DQ6EQ6GQ6IQ6KQ6NQ6RQ6TQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6hQ6jQ6lQ6mQ!|G$!|5$Q!|=&Q!|8&Q!|3&Q6s!zl,uQ!{w$Q6wQ!{m$Q6|Q!{X+!t~$4Q6}O7Q6~Q7!vr%!wh%!w\%:Q75f!wU%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$KO4O@g02^9g02_FS76Q2MQ2_g02_bQ4;!#@Y$2sp!#@^0O6S77Q!/2U+bQ1bO4S78O4Q!si&!w{&77Q78O4O2p+04[!#IG&p+04_p+04!'u,&!#FQ&`Q!&NL-!&Pn$S79O2S7:!&R4$a;S7;Q1<!#H7%b!/+X,!yh$RO3S7<O2O2!#Mp1!t%14!+st$7=O2S7>Q2fQ!s|75H!sw&?!swD!&Nx+5O1S7!&Zn+7AO2S7B!t1;74!t1&C!t1A49O1S7DO2S7E!sr;1O!tL&F!sz&G!u,M2kO1S7H!u%%I!s,%JO2S7K!t<>2?O1S7L!t<&M!t<D5!&ch$7NO2S7O!t#?PO1S7P!t#&Q!u=M1!vE$!+~p'S7SO2S7T!t9>5@O1S7U!t9&V!t9A60O1S7WO2S7X!sz?!sM$Y!sz&Z!u5Ki!u,,[O2S7\!t1>3QO1S7]!t1&^!wAE]!t#%_O2S7`!{W<;!sw&a!w9NZO!#Nf+7bO2S7c!u/>1zO1S7d!t6&e!t6D3d!t#%fO2S7g!w;?YO1S7h!t#&i!t#&!u4C5XO1S7j!u7,kO2S7l!t6>7jO1S7m!t6&n!t6%O2!s$7!#YqX!'y5%4!'y5f4!'y5+4!'y5E4!'y574!'y5H4!'y5<4!'y5%4!'y5?4!'y5H4!'y5>4i!#YqpbQ7:!x{3dQ!#9X7cQ!#9@4eQ!#927cQ!#8`4eQ!#8R7cQ!#8?4eQ!#8%7cQ!#7T4eQ!#7>7cQ!#6~4eQ!#6h7cQ!#6>4eQ!#6$7cQ!#5m4eQ!#5W7cQ!#554eQ!#4w7cQ!#4_4eQ!#4Q7cQ!#4&4eQ!#3l7cQ!#3T4eQ!#3>4cQ!~l5eQ!~VB!t7/d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,9d!y,6f!y,6d!y,6f!y,@!#8[X!'{]%4!'{]f4!'{]+4!'{]E4!'{]74!'{]H4!'{]<4!'{]%4!'{]?4!'{]H4!'{]>4m!#8[pf!~%6h!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%9g!~%6i!~%6g!~%6i!~%A!t5/h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX9h!xX6j!xX6h!xX6j!xX>!#7YX!'}S%4!'}Sf4!'}S+4!'}SE4!'}S74!'}SH4!'}S<4!'}S%4!'}S?4!'}SH4!'}S>51!#7Ypj!}T6l!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T9k!}T6m!}T6k!}T6m!}T?!t3/l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'9l!x'6n!x'6l!x'6n!x'<!#6WW5!'~~%5!'~~f4!'~~+4!'~~E5!'~~75!'~~H4!'~~<4!'~~%4!'~~?4!'~~H4!'~~>55!#6Wpn!}#550!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#9o!}#551!}#6o!}#551!}#=!t1-50!wV62!wV850!wV62!wV850!wV62!wV850!wV62!wV850!wV62!wV850!wV62!wV850!wV62!wV850!wV62!wV550!wV62!wV:!#5UX!+$3%5!+$3f5!+$3+5!+$3E5!+$375!+$3H53!#5U;5!+$3%!sI$!#5U;5!+$3H!sk$!#5U;9!#5Uo52!|R64!|R93!|R65!|R93!|R65!|R93!|R65!|R93!|R65!|R93!|R65!|R93!|R65!|R93!|R65!|R63!|R65!|R;!t//4!w%66!w%94!w%66!w%94!w%66!w%94!w%66!w%94!w%66!w%94!w%66!w%94!w%66!w%64!w%66!w%8!#4SX!+$z%5!+$zf5!+$z+5!+$zE5!+$z75!+$zH5!+$z<5!+$z%5!+$z?5!+$zH5!+$z>5=!#4Sp6!{}68!{}97!{}69!{}97!{}69!{}97!{}69!{}97!{}69!{}97!{}69!{}97!{}69!{}67!{}69!{}9!t,/8!vT6:!vT98!vT6:!vT98!vT6:!vT98!vT6:!vT98!vT6:!vT98!vT6:!vT68!vT6:!vT6!#3QX!+%K%5!+%Kf5!+%K+5!+%KE5!+%K75!+%KH5!+%K<5!+%K%5!+%K?5!+%KH5!+%K>5A!#3Qp:!{P6<!{P9;!{P6=!{P9;!{P6=!{P9;!{P6=!{P9;!{P6=!{P9;!{P6=!{P6;!{P6=!{P7!t'/<!v#6>!v#9<!v#6>!v#9<!v#6>!v#9<!v#6>!v#9<!v#6>!v#6<!v#6>!v#4!~OYC!~O&@!~Og?!~O,?!~OFA!~O8B!~OI?!~O=?!~O&?!~O@?!~OI?!~O?E!~Oq>!z{6@!z{9?!z{6A!z{9?!z{6A!z{9?!z{6A!z{9?!z{6A!z{6?!z{6A!z{5!t%/@!uR6B!uR9@!uR6B!uR9@!uR6B!uR9@!uR6B!uR6@!uR6B!uR2!}MYG!}M&D!}MgC!}M,C!}MFE!}M8F!}MIC!}M=C!}M&C!}M@C!}MIC!}M?I!}MqB!zN6D!zN9C!zN6E!zN9C!zN6E!zN9C!zN6E!zN6C!zN6E!zN3!t#/D!t}6F!t}9D!t}6F!t}9D!t}6F!t}6D!t}6F!t}0!|KYK!|K&H!|KgG!|K,G!|KFI!|K8J!|KIG!|K=G!|K&G!|K@G!|KIG!|K?M!|KqF!yy6H!yy9G!yy6I!yy9G!yy6I!yy6G!yy6I!yy1!s}/H!tP6J!tP9H!tP6J!tP6H!tP6J!tP-!{IYO!{I&L!{IgK!{I,K!{IFM!{I8N!{IIK!{I=K!{I&K!{I@K!{IIK!{I?Q!{IqJ!yL6L!yL9K!yL6M!yL6K!yL6M!yL/!s{/L!s{6N!s{6L!s{6N!s{+!zGYS!zG&P!zGgO!zG,O!zGFQ!zG8R!zGIO!zG=O!zG&O!zG@O!zGIO!zG?U!zGqN!xw6P!xw6O!xw6Q!xw+p!{9$!0w#,!sm$!vt&!si'Q!$`%%52O2S7oQ2fQ5LQ4}!$z|$7p!t=/!sR+6O2S7q!sR&!+Fh6!$kI,rO2S7s!su&t!z][X!z]&U!z]gT!z],T!z]FV!z]8W!z]IT!z]=T!z]&T!z]@T!z]IT!z]?Z!z]qSQ!y?%!y41TQ!y%%7tO5g02aeQ4;!w^/!$tx3p,2HLO8Q3Wg02cC!sUK1^Q1!,K[+O2g02db!scR@!sc-fA!scLLQ1nQ5}!/`~-O2S7u!%<E&ga!sqU@!sq0v!sq$!w'%!1?x,p+05!,rm$g02iAS7w!sA0^!y+/!xa%^!$ld,hO1S7x!$jS%yO2!yv&!}r,5JO2S7z!}[&{Q5PO2O1S7|O3!s{<yO1S7}!s{&~!s{+7t!+Mr$80O1S8!0p^Yp+05!,q~%5!,q~f5!,q~+5!,q~E5!,q~75!,q~H5!,q~<5!,q~%5!,q~?5!,q~H5!,q~>5!,q~h!y}2`!z@'j\S82!sA0a!z@5aQ2t!y,%!z#,44O2S83!z#%84O1S85!s`8z!s`%7{O1S86!sI77a!t'31OQ7IO1S87O2S88!t3&9O1S8:!sh8^!sh+5v!sT&;O1S8<!sT8?!sT,y!sT&=O1S8>!|32aQ7V!ti35wO2S8?!s]&@O1S8A!1&~&O!#L'%!sj/bQ!}^$!}74bQ!|y$!|f_!-u+%5c!|fg!-u++5b!|fF!-u+75!-u+H5!-u+<5!-u+%5!-u+?5!-u+H5!-u+>5!-u+e!sb%f0Q!|Q2c!z45dQ7C!{o&sO1S8B!sI8G!sI%8?O1S8C!sI8M!zO&PO1S8D!sI8Q!sI&yO1S8E!sI8Z!t7&3O1S8F!sI8e!t}&zO1S8G!sI8i!sl&8O1S8H!sI8n!tZ&vO1S8I!{j2d!#9{&g!#9s$8J!#9s%UO1S8K!|e/O!|i6e!#4E$!#3~6e!#3~$!#3v6!$uJ$Q!#3O6!$v8$Q!#3<6!$yx$Q!#3%3!$wi$Q!~bAf!~b:f!~be!-{X%5g!~bg!-{X+5f!~bF!-{X75!-{XH5!-{X<5!-{X%5!-{X?5!-{XH5!-{X>5l!~bk!~h+!xM2CO2Q!~J7g!~J%!~B7g!~B%!~:7g!~:%!~27g!~2%!~&7g!~&%!}z7g!}z%!}r7g!}r%!}j4gQ!}\$!}TEh!uY=h!uY=h!uY=h!uY=h!uY=h!uY=h!uY:h!uY9!se3i!#4,<i!#4,<i!#4,<i!#4,<i!#4,9i!#4,Fj!#4,9j!#4,d!/'O%5k!#4,f!/'O+5j!#4,E!/'O75!/'OH5!/'O<5!/'O%5!/'O?5!/'OH5!/'O>60!#4,~5j!}7=k!}7=k!}7=k!}7=k!}7=k!}7=k!}7:k!}7Il!u<=l!u<=l!u<=l!u<=l!u<=l!u<:l!u<7!sc3m!#3K<m!#3K<m!#3K<m!#3K<m!#3K9m!#3KFn!#3K9n!#3Kc6!/2d%5o!#3Kf!/2d+5n!#3KD6!/2d76!s:&!#3KB!/2d<5!/2d%5!/2d?5!/2dH5!/2d>64!#3K~5n!|r=o!|r=o!|r=o!|r=o!|r=o!|r:o!|rF60!tw<60!tw<60!tw<60!tw<60!tw960!tw5!sa31!~i<61!~i<61!~i<61!~i<61!~i961!~iF62!~i962!~ie!/9?%63!~if6!/9?+62!~iF!/9?76!wT&!~iB62!~i<6!/9?%62!~i?!tp2!~i;!sk$!~i<8!~i~!xM$!|U;3!|U=3!|U=3!|U=3!|U:3!|UE4!tZ=4!tZ=4!tZ=4!tZ:4!tZ3!s_35!~/=5!~/=5!~/=5!~/=5!~/:5!~/G6!~/:6!~/e!/?8%67!~/g!/?8+66!~/F!/?876!/?8H6!/?8<6!/?8%6!/?8?6!/?8H6!/?8>6<!~/~!xM$!|8;7!|8=7!|8=7!|8:7!|8C8!t==8!t==8!t=:8!t=1!s]39!}M=9!}M=9!}M=9!}M=9!}M:9!}MG:!}M::!}Me!/DO%6;!}Mg!/DO+6:!}MF!/DO76!/DOH6!/DO<6!/DO%6!/DO?6!/DOH6!/DO>6@!}M~!xM$!{s;;!{s=;!{s:;!{sA<!sx=<!sx:<!sx/!s[3=!|k==!|k==!|k==!|k==!|k:=!|kG>!|k:>!|ke!/I+%6?!|kg!/I++6>!|kF!/I+76!/I+H6!/I+<6!/I+%6!/I+?6!/I+H6!/I+>6D!|k~!xM$!{V;?!{V:?!{V?@!s[:@!s[,!sY3A!|1=A!|1=A!|1=A!|1=A!|1:A!|1GB!|1:B!|1eF!|1&C!|1gB!|1,B!|1FD!|18E!|1IB!|1=B!|1&B!|1@B!|1IB!|1?H!|1~!xM$!{98C!{9=D!{9=D!{9=D!{9=D!{9=D!{9:D!{9GE!tw=E!tw=E!tw=E!tw=E!tw:E!tw5!sa3F!}0:F!}0e!/Ng%6!/Ngf6!/Ng+6F!}0F!/NC76!y~$!}0E!/NC<6!/NC%6!/NC?6!/NCH6!/NC>6L!$2Sm!xG/G!zV=H!zV=H!zV=H!zV=H!zV:H!zVEI!tZ=I!tZ=I!tZ=I!tZ:I!tZ3!s_3J!|0:J!|0e!/R=%6!/R=f6!/R=+6!/R=E6!/R=76!/R=H6!/R=<6!/R=%6!/R=?6!/R=H6!/R=>6P!|0zK!z9=L!z9=L!z9=L!z9:L!z9CM!t==M!t==M!t=:M!t=1!s]3N!{N:N!{Ne!/UU%6!/UUf6!/UU+6!/UUE6!/UU76!/UUH6!/UU<6!/UU%6!/UU?6!/UUH6!/UU>6T!{NzO!yt=P!yt=P!yt:P!ytAQ!sx=Q!sx:Q!sx/!s[3R!zl:R!zle!/X3%6!/X3f6!/X3+6!/X3E6!/X376!/X3H6!/X3<6!/X3%6!/X3?6!/X3H6!/X3>6X!zlzS!yW=T!yW:T!yW?U!s[:U!s[,!sY3V!z2:V!z2e!/Z/%6!/Z/f6!/Z/+6!/Z/E6!/Z/76!/Z/H6!/Z/<6!/Z/%6!/Z/?6!/Z/H6!/Z/>6\!z2zW!y::X!y:=Y!y::Y!y:0!s[2Z!s[:Z!s[,!ymY!/[f%6!/[ff6!/[f+6!/[fE6!/[f76!/[fH6!/[f<6!/[f%6!/[f?6!/[fH6!/[f>6!/[fh!x?/\!xW:]!xW-4<Q!/{jb6c!xf&`!xfg_!xf,_!xfFa!xf8b!xfI_!xf=_!xf&_!xf@_!xfI_!xf?!29qh!/{Fe6!&Zx%6!&Zxf6!&Zx+6!&ZxE6!&Zx76!&ZxH6!&Zx<6!&Zx%6!&Zx?6!&ZxH6!&Zx>6!/U/i!/{Fd6!&NS%6!&NSf6!&NS+6!&NSE6!&NS76!&NSH6!&NS<6!&NS%6!&NS?6!&NSH6!&NS>6!/K2i!/{Fd6!&C0%6!&C0f6!&C0+6!&C0E6!&C076!&C0H6!&C0<6!&C0%6!&C0?6!&C0H6!&C0>7!/A]i!/{Fd7!&8g%7!&8gf6!&8g+6!&8gE7!&8g77!&8gH6!&8g<6!&8g%6!&8g?6!&8gH6!&8g>7!/8gi!/{Fd7!&/H%7!&/Hf7!&/H+7!&/HE7!&/H77!&/HH73!x6<7!&/H%!sI$!x6<7!&/HH!sk$!x6<!/0Ui!/{Fd7!&#'%7!&#'f7!&#'+7!&#'E7!&#'77:!x6I!&#'<7!&#'%7!&#'?7!&#'H7!&#'>7!/%#iGQ4Hg02l7!vz&!'LP7!wE$!'Mj%8!'@H$!s8'!sJ$2Q65O1S8MO1S8NO2S8OO2g02mL!w2$!x2++078p+06RO!%<|+79Q7sQ2b!v9&8O1O5g02nj!wW$!sa/9p+06S!sa/:Q4}Q2f!-u6'O5g030Fp+07;!s`/:p+06T!s`/;Q5F!tC$u!sF$!sa&1fp+07<!sa/;p+06U!sa/<Q83!sa$!wj$;!sa&3A!w[$!sa/<p+06V!sa/=Q88!sa$o!sF$!sa&4`p+07>!sa/=p+06W!sa/>Q8?!sa$r!sF$!sa&6<p+07?!sa/>p+06X!sa/?Q5v!vD$A!vD-7Vp+07@!s`/?p+06Y!s`/@Q5y!s`$@!s`-9!|9$A!s`/@p+06Z!s`/AQ7z!t}$!}H$@!sa&:RS8PQ1n!uw&AO1Q1n!s[,C!v=%f0O5i2L1z!zf$Lf4Q1qp+074O6!sR,B!vi'qO5Q!s{&!v9$B!s{2D!vW%f0O5!sv,t!sv4C!v~'t!tx%nS8Qg03;OS8Rg03<]S8!-zr%7Dg03=iS8Tp+07Gg03?3S8U!tC$KQ1np,1S!s0%Q2U!s9'!0X5&!s=$!z3%CO1!s6&!-}5'!sE&q!s>'A!s>0!%B_'!sM&t!s/'c!su1!zW%!s6-U!s62X!s62\!s6+VQ1!3@=5!s$/g03?PS8V!s0$@]S8Wg03AfS8XO4S8YO3S8Zg03C0S8[g03D>S8\g03EJS8]g03FXS8^g03GfS8_!3Fs7!s%T73O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wg03I4S8xQ7r!#5q$y!'Vb$8zQ5PQ1OQ11Q!-m0%8{O3S8|Q8\Q8wQ4|Q52O3S8}O2S8~Q2KQ8RQ8[Q!sH&!v8$!t3$90O1S91Q1vQ56O3S92O2S93!sX%g03JBS94Q!t?%2!'AD%8xQ1bO1O4S95!sO+KPS96Q2|g03L^!sI'!sQ/7!tT-\Q8]Q8^Q8wQ8xQ44!uT$98!uT%99Q5PQ!uG$9:Q!u9$9;!sc,9:Q!ts%<!s:&94Q!sY%!tn6=!tC-}!s^&>!s^,8wQ7rQ2bQ!yB>!v@%?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO4S9H!t0'7!tq-1Q5SQ2f!um$!us-5D!us%I!us&J!s;$PO1S9KO2S9LO4S9M!vZ09J!v?,N!v?&O!v?-N!u_&P!tL-J!v?:Q!v'044!v',!uF%RO1S9SO4S9T!uK:DQ2fQ9IO4S9U!ss05D!ss&!vV%VO4S9W!sH'!yA&MP!t[$jO1S9XQ!sJ%Y!t-12!vS$!yE/|!vP%Z!vP&[O4S9\!v@1[!v@,]!v@&^!v@-]!v@&_!t9-[!v@:`!un94w!un$ZO4S9a!vc1|!u$$_Q!yA%bO4S9c!un2NBQ9b!t4/dQ2VQ8RO1O3S9eO3S9fO3S9gO3S9hO3S9iO3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sO3S9tO3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9!vD$|O3S9}O3S9~g03O4S:0Q7sQ4}Q53p,1SQ4@!s,&fQ!'Q\&iQ!%]d&:1!'ZK%7s!'ZY-7tO!'ZY0:2!s\$!%Se%:3!sN'zO2S:4!s_-{!s_35Q6F!%Ux1:6Q3[Q6O!sZ'vO2S:7!s]18!'SL0!'S^$!'SRFiQ!%Kj&:9!t/&8?!uR/8@!tq3:Q6i!%M#':;!']U&y!s\0=!s\3<!s\$!%N3%:=!s\'v!s\0;!s\3>Q6i!%by':?!sN&4}O2S:@!vf-p!s_3A!'U}<F!%Zk1:BQ3^!v~-uO2S:C!su1D!'V\/6iQ!%P{&:E!u2'8!u@0!'fi2:F!s\$!%Rf%:G!sN'3!s\04!s\3HQ1!'Ws3g03PRS:IQ1nf1O2S:J!'W}&g03Q0S:K!'X&8!'XA=g03QTS:!3AL$3O2S:Mg03R7S:Ng03R^S:OQ1nQ:M!'Xd&rO2S:PO3S:Q!'Xl%S:R!'YL@:QQ6{Q!so23SO2S:SO3S:T!so&!'Y_<i2M4__x1pB012M!tz$]Q1^f0Q2\f0!tc&UO2S:VQ1dQ:U!s>%!t2%W!#O#$112Mf0p,1SO!'^o$!'ZR}i2N!'__&!'aQ$Ni2O!s8'!'aQ$Oi2P!s8'!'aQ$Pi2Q!s8'!'aQ$Qi2R!s8'!v-%Ri2S!s8'!v:%Si2T!s8&3!'\z$Ti2U!s8'!u`%Ui2V!s8'!v|%Vi2W!s8'!'aQ$W!s+$KS:X!vz%p,1S!#5C$1dQ7s!%Zs'@O2S:YO2O2e!#5~':1Q:2Q:3Q:5Q:6Q!#4B[:9Q::Q:;Q:<Q:=Q:>Q:?Q!~/>:BQ!}V2:EQ:FQ:GQ!|N8Q!|?,!zpBMQ:N!zp34|O2S:ZO3S:[!{a+\!zq;!zi-!zf+!sh%]O2S:^!zO~!zO6!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!y/&!y%'!#7$$_eS:`!xl~!xl~!xlF!xf152O2S:aO3S:b!y,$T!'g=A!xi/!xg%52O2Q:W!#45~!#456!s+$!xdcQ53Q:YO2eS:cO<g03SAS:d!uQ%g03S[S:eQ8YQ8zO2S:fQ8{O2S:gQ2\Q!s?&wO2S:h!{d&iO!1\<&:h!vy&j!s4$f!%mb$:kO2O2eQ!#V&+!sj$~O4eQ8QQ8RQ8ZQ93Q9}g03TeS:l!#C&+m!1e=&nQ5MQ1bO3S:nO1S:o!s<&7sQ2\Q22Q5MQ7tO2Q5}!sd,p!#aC+S:qg03UFS:r!sF,sQ6M!#`d&bQ:p!#5q$:p!sE$!#=U&S:tg03UmS:u!s`,vQ1d!t`&2S:w!sk$!s7$!sk%^Q:p!sB$!sk,xg03VTS:y!sk,zQ:n!u='t!%s@$!sS&{g03W:S:|!sS,}!sS,:pQ7s!sS,~!sd$!s=$1nQ:l!#EI1;0!vb,1g!vb%;1O1S;2!s<&!#Y:+\!1c`%5L!sk33O2Q7v!vn-;4Q:r!sL35Q6LQ1]Q:7Q1dQ7v!s=$!uz+;6Q:u!sY3!sP$!tf%2S;8!vh&1g!t<$Q1^!sl$!vh/;9Q:y!sl3:Q;1!uD&;3!vi/;;Q:|!sT3<!sT,7v!#`W+!sZ+=!sk$!sC$!vp&!#E;/;>Q!vZ,A!vZ7!sU1?O2Q7u!vZ/@!vZ$!sL1A!vZ'C!vZ$u!vZ2B!vZ$!sY1CQ!vO0u!vO&u!vO2D!vO$!sa1E!vO-?!vO0F!vO$!sT1G!vO-!tT,!sZ,H!sk$!sC$!vO$p!+3_';I!}x-H!z<&JO1S;K!s<%!#aP$!}y%HQ5L!sa-LO2Q5~!vV/MQ:r!sG-N!++S%!s4%OQ1]Q6H!}?$~!s:$!uy,PQ:u!s_-Q!sK$H!z3&R!}u'H!t=$Q1^Q!+;r$!sg-SQ:y!sg-TQ;J!v]'L!v]0UQ:|!sO-V!sO,5~p,1S!sP,W!sa$n!t:$n!#QV&!'|-hp-0!s%/!~Y$!s%12KQ6og03W`S;Xg03XLS;Y!#J\$Y5S;Z!sJ$!v<$[Q!s?$Q!s:&`O2S;\!s4'!+;$&S;]O3S;^O3g03Y^S;_O2!t2+ZJS;`!sl1eO2S;a!s:1dO2S;bQ!tU'[6S;c!s1&_!vF$!/K9';d!sZ'cO2S;eO3S;f!s9'aO2S;g!4#:%;hQ;X!sy+\@S;!1o=$3\iS;j!s|$!wm$k!sd'_O2S;lO3S;m!tl'c!s+$!tA+fO2S;nO3S;o!sH4[O3S;p!s='g!s/'i!s+$kQ;\O3!s4-!vQ$q!#gm+Q;_O2O2S;r!vY%Q!s/,`Q!u@-Q!tj,!tQ+e!s/'p!tC1!uZ$2sO2S;s!tN&!t@5!#B6&!s=+!#QT+]RS;t!sp$!s+-!+&`%f6!s<0!#Q|$6O2S;uf6!sK'O4!s2/S;vO4f2!sn:!s6,!sr%4O2S;wO4O4S;xO4f1Q!tZ5!tJ/5O2S;yf3!tJ9!tb=zO4!#S},^0S;{!#D{7!s=9g03^TS;|!#TXS!#Ed&!z@$}g03_8S;~Q6z!#SD&6S<0Q39Q6v!#F_CL!xV$kO2S<1Q;~!#Fp$g03__S<2!vF$}!sK&46O2S<3O3!s6&5[O2S<4O3!tD'8S<5!tD+!v$P!udBzQ6{g03`BS<6!uu,1gO2S<7Q10Q1!4Jm&O3S<8!#NP&<9!t\+!#X]UQ6zQ:N!ub&7RO2S<:!t$+;g03`eS<<!sf7f8O6S<=!v0%>!v0Z!y,W<8Q!xu3?!xuJO!sf$1Q:PO3S<@!xx+Q!xs%<8Q:MO3S<AQ<:O3S<B!xc-C!uYBg03aIS<D!uGU!zK'amS<E!zm,1!4O&%2S<F!tu&!y%%2TO2S<G!s:044O2S<H!s4':O2O3O3S<IO3S<JQ!s-%KQ:NQ<1!#O4'!vJISO3S<L!sa$J!#]O'S<M!xaC!x3A4!x30S<N!suC!vx:!{Z:!zr:9O6S<O!tiB!ub$!#4'%PO2S<P!tt+QO7!t@R:O6S<R!t@G!~T%!~I%3~!~D%S!tH+T!w<%U!vEC!~bX!+F0'2!s%O!/n5Q!+X8$!s$_S<VO2S<W!zJ0S<X!wB;;O6S<YO7!vR+!}T\!#Xk+8{O2O3S<Z!#^o+!}k%<FQ<GO3S<[!vn'vO2S<\O3S<]!tz+^!tz;<O6S<_O7O8!s$/!#Yh@i2X4__x!$6[$Xi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x!$-M$[i2\4__x6!s4$\i2]4__p!#h:$]i2^4__p!sz%^i2_4__p!sz%_i2`4__p!sz%`i2a4__p!sz%a!#GzD;Jg03bPS<!0}4%S<a!#Iq$f3!#LP'f6O2f4!#LB,<b!#W'-f6O2S<cf!+RJ'S<dQ:nQ!sy,e!#Jl%2\f5Q7rO2!#XN'f3O2f7!t%/fQ!#Zu&Q1ef4!1]T$<g!s-&hf5!#ZX&f5!#jx$<iQ<gO2O2S<j!u1&7!#Nr$<k!sr$]f<!sX&7!sX&l!#3I%mO2Q1]f=Q1^Q<lQ41O2S<nO!$to&^Q<VQ1ef7!tK&oO2S<pf?O2!tr+f7!#\X$<q!u#&8Q2TO2!y}$O2fA!#p^0!s+D12M!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#f:$_!s+$`!s+$af0Q1^Q7qQ2\fT!&M%$2S<rQ4!vQ$3}p!2@f$<sQ3PQ1dfS!#ZF$<tf?fSf!$9o%2spfTfDfXfYp+03@p+03Dp+05Up+05]O!#a6$;i2b!#l%$3!+PX%bi2c!s8'!#n,$ci2d!s8'!#n,$di2e!s8'!#n,$ei2f!s8'!#n,$fi2g!s8'!|m%gi2h!s8'!|y%hi2i!s8&!+PX%ii2j!s8'!#cX$ji2k!s8'!}c%ki2l!s8'!u&%li2m!s8'!u&%m!s+$Ki2n2r!s\%ni2o2q!s2%oi2p3H!te&pi2q3H!u+&qi2r3H!uK&ri2s3H!uj&si2t3H!v1&ti2u2r!to%ui2v2q!s2%vi2w3H!vh&wi2x3H!+Ta%xi2y3H!+U$%yi2z3H!+UG%zi2{2H!v/%{i2|2r!s>%|i2}2q!s2%}i2~2H!t~%~i302H!t}$30i312H!t|$31i322H!t{$32i332H!tz$!#qH%0i341q!s7$4i352H!s=$35i362H!tq$36i372H!tp$37i382H!tK$38i391H!s1$9!|@&!#eh-9!|}$u!#79%v!#eh'<u!&`=$<wQ!#e]893!#e]05Q9|g03bmS<x!sN'p,1SQ3SQ7sp+04N!#m;~!#m;b!#7?%!#m>=!#?<n!#Jx$M!#;B'y!#;B:3O6S<zO7S<{!#=A+y!#;DB!#:N$S<|!#9e&!#8s&0O2S<}f!xb$~!s:&1O2S=!#5T4]S=1f0Q3Up,1Sp+05jO!zJ%!#nc~!#nccS=2!#t9~!#t9c!+\A`zQ6{Q:S!#szA!#cb%3SO2!+\A~!+\A,!wyb3!wy=!+km$OQ5\O1S=4O2!+kr+!s4$!+kr%fQ1g!s7$S=5!#>+0!+kz/=4f!+kz1!+kw/!sb0!sC$!#4F~!#4FK!#De/!yW3!#]n@2O2S=6f2!#]V,!s2:S=7f!zM+!#]l+!#Q%~f4O6S=8!#K&ATQ:NQ!#Pv'!#PsS5O6S=9!t2H!|f'!t4$!#PZu!#N\%!#Wn-9O2!#W#$=!#\I'=;!uA;6O6S=<!tj-!uKG!#S@,5\O1!#`;,!#9;GX!#9A$!#La$!#LY$!zP3!#IT$!#zZ$W!#Fn%Q1]f3!s8&4!$a-$!#ID02Q4;O!z\$=!#Jk,2Q3SO2Q!}z3!#Hb3!#HJ/f0Q42Q<sQ3Pp,!&pG$Sp+05Hp+05PO!#DH$!#5X$b!s+$c!s+$d!s+$e!s+$!+ru$g!s+$!+rJ$i!s+$j!s+$k!s+$l!s+$mi3:!#F&&!#C3$:i3;!s8'!#CQ$;i3!+s-%3!$6{$3<i3!+s-%3!w0%3=i3!+s-%3!w<%3>i3!+s-%3!$6{$3?i3!+s-%3!$6{$3@i3!+s-%3!$6{$3Ai3!+s-%3!#DY$3Bi3!+s-%33!#Dq$Ci3!+s-%33!u&%Di3!+s-%33!u&%Ei3!+s-%33!u&%Fi3!+s-%33!u&%Gi3!+s-%33!u&%!#8X$KS=>Q:XO:Q2;Q6p!4U?$=?Q=!4eP'?Q=?O1S=@g03dIS=A!#DO%E!$e^%:eQ!$Z^$HQ!$ZYUD!$ZYpD!$ZY1D!$ZY1D!$ZY1D!$ZY1D!$ZYHQ8VO3Q8WQ8XO4S=BQ8zO2!&v@%!#uu'4g03eOS=CQ=?f0O2S=DO!%3}$ng03f1S=Ef0O1Q:eQ=B!$M8'2O3S=FO2i3I2bspB013I!#I755!#I707Q9{Q6B!#U|%!$0~%!sx'S=GQ=GO3!sk47O4eS=H!sn-;Q9zQ:0Q83!$M#?!$89~!$89z!#8DV!$>>1<HO3S=I!#8<'J!sdA=IQ6{Q!$FUE!#7Z$Q1!$FM144O2S=KO2S=LQ1dQ=KQ!$FC~!$FC:!s+$!#DTaM!$D{,83!#D&$8!$9F$!$Do$:`Q:cO<!#]Q+!#R@%9O2S=N!#[i$=OQ!$9,&!$8z$=N!#\u$=P!#RC7;!|21<Q9yQ:l!$NA'=QQ!$8_'8!#`:'MQ84!$8_$!sN+R!#_D,=SQ:r!sA,T!$8Z/=R!uP%=R!$8Z0=UQ:u!s[,VQ!$8J-!s[%^Q=R!$,S0=WQ:y!s[,X!$7p+84!$,R-=YQ:|!sN,Z!sN,=RQ83!sN,[!s_$!s=$1nQ;0Q;4Q;5Q;6Q;7Q;9Q;:Q;;Q;<Q!$4x1;>Q;@Q;AQ;BQ;CQ;DQ;EQ;FQ;GQ!$1y1;IQ;MQ;NQ;PQ;QQ;SQ;TQ;UQ;VQ!$-v~!$-v>!$&$%X!$%h<\!s/'qQ;mO!$%Y-S=\!sfF!$'v1sQ;]O3!sq3!sn4gQ;^!sB1=\!$&o2S=]!#JI1=6!$%D=;w!$%:/4!s2ES=^O4S=_!#JOB!#Jf:!#}9C<;Q=<O7O8S=`!#|9Y!#{KS!#7K$aQ;~Q!#{/-=b!#w0CM!#wR~!#wR'7O6S=cQ!#vr?=Q<TO7S=dO7S=e!#L>Y<XQ<O!#s+D<^Q<R!#qW&S=f!#J{OY!s+$Z!#K/5B012`!s+$!#pR?!#ol-4O2S=gf5O2S=!16S%S=iQ!#oc-4Q44!#oc-2O2!sV%j!#5>+k!#of/3!#n9$=l!s-$f4!#Kv'4!#o1$=mQ=!5OE$!#Lz$8Q1^Q<i!#Lz,9!s8&!#Lz75!#Lz'nf;!#o=-5!#:R%o!tV&6!#o=/=!#o=6S=p!#MP?!#o4-!#o$>!#nn$!#nb$<t!4yk&!#nT$!#nR,!#nM&>S=q!xM$!#M~k!s+$K!s+$n!s+$o!s+$!,BM$!t:%!,>x$s!s+$!,BV$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#N2%!#M~$!#Mr$!#kA%!s2$!#M`$!#MT$!#MH$!#M<$!#M0$!#jw&=OQ!#ja&<wQ!#?99<!#?90=Q9xQ!#jQ483!#jQ$=2Q=3Q=>Q=M!#Mw$!#Mo-=@Q!#Mb6=BQ99!#Jk5Q=DO3Q=FO2!#J2;=!tk1>Q9w!#k|~!#k|i!#^V;=6!#]k-S=r!#]nY!#Zv@K!#l</!#Z5G!$2M+!#7@\=8!$'Fbb!tZ$]!u/I!#;c$!$'I&56O2S=sO3!ur$[!#^y+!#\FP!#\4/!#6n&1!#6n%t!s-&uf0!#I%%WQ=t!#6>&==f3!#6+-2!$^Y$!#7Y&2TO2S=v!#6+%!t'&=v!u/$!sU%4|!#73$!#\Y@f0Q42!#\G-31p+05NO!#yO$!#5Go3:!s+$!sz$3<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!#NG$K!#x>&j!#4E-:i!#4E7>!~X1HQ9vg03fnS=w!sN+!%=q-CO1!s0,f:g03hBS=!yA$!sG-!#Jf&!#YQ'f0O!$/Y$L!$l_~!$l_~!$l_E;~!~m/!{s?S=y!vC+f0!v;%1!s>$zf0!vT&^O1!$f^~!$f^k5}!xh/!,jL$2Q5HQ3hQ2bO1S={O2S=|O2S=}O2g03h`S=~!s[-=}Q6;!#Rj+!s?+O2S>0Q1d!sQ0O2S>1!~i%!sC3!tK/24O2S>2O2S>3O2S>4!tH$iCS>5Q>0Q>1!s+$4g03ilS>6!s4$0Q6Ap-0Q>0O2O3Q6>!#4S%1d!wm$!x%$4!s4%!#_p$jRS>7Q1df1f0O2O1i3J1ypB013J!sS%S>8!|F7!,j^&!u_,Q=}Q>3g03k0S>9Q1n!s%4f!tR0!s19f!sS&!t,$g03kVS>:!t|+l9S>;Q1f!t|&4O2i3K1m!t~$Ki3L1n!s1$LS><Q1gQ1g!tu'gO2S>=Q=|Q>2Q!tl822!tlE!sJ$!tl+Q!tg'Q>;Q22!tb,!t]%!tX'>Q5HQ5H!sZ&5HO2S>?Q={Q24g03l]S>@!,[N%!s%%3hQ3h!tO:6?!sm&3hf0O!%Ma&4S>AQ2bQ2!,[l&!yP%BO<S>COBOBS>DO<O6!#4f~!#4f-JQ1gQ!zw%E!#{<+>2O!#{<&>!&Mp1S>F!#{4/>2!#{42S>G!#{7/!sh0!sF$H!#6-w!#@iQy!#6_C6{!$DI&!#u6,1iO1O3S>IQ6|!#u>'S>JO7S>K!#VeC!tCI!t=/:!#vM-7S>L!#A0B!zY$]Q<}Q1df0Q1lO2S>MO2S>NQ1]Q=0Q1df1Q69O!xd$O!#?y-!#8\'`O1p+07UO!t5%!#8a~!#8a]i3M!#s1$2!#MQ%Mi3!%-F&!#M]%!t$%KO4O3O6O8!#LJL8wO2S>PQ7r!#LM$b!#LH&!#c9%!#oy-9GO2O3!#L_=H!#ok3uQ!#o5/MQ9tQ!#A:,!-yK&Q5Vp+03@Q!#A&$5V!xL$!#b~$V!#@t-!#4_$V!#g7$5V!#;`3fO1S>QO2S>RO2S>SO2Q=~Q5VQ>SQ:lQ5F!,{^$!$nu&Q5FQ!$nt,!sF'S>T!t0&!s6'U!#hA+Q:r!sn,O!#<O+>U!#3S$>U!$nt/Q:u!sU,!$nb,!sU%^Q>U!#h5/Q:y!sU,!$n2&>T!#h/,Q:|!sH6UQ5F!sH+>T!s:&1!#g~~!#g~G!#?h,2\fF!#m6$>VO2S>W!vL$VQ>SO2S>X!#?d%!s<'!xH/!wJ%YO2S>ZO2S>[O2Q>5Q>WQ>X!s+$[Q>6!s/$W!#?S&W!#?SA>8!tI$V!#;~&VO2Q>SQ>ZQ!#>g^!#=z'>=Q>RQ>Y!#=o_!#=>'>?Q>Q!s/$!#=-L>A!|i$HQ>?O<S>\!#<c$]!#<c,!,qP_!#<?$!wY$^!#<?,Y!#<?+Z!#<?2_!#<?0Y!#<?4`!#<?0Z!#<?2!$TlE!$px+!#lF$!$rU08aO2S>bO3S>c!sH'!s?$73O2S>d!s:'!s_/b!#lm'>e!$qs6!t#%bO2S>f!sf-!s/%a!#mv,qO3S>g!#nE/!#nG5!sX+[Q;\!#nn;!ty,!tv+aO3!sa-mO3S>h!#pI+>i!v9C`O2S>jO3S>k!u=7f!u{'l!u{6>b!u54bQ!ub<`Q!skB!s/+\!vT&m!sn7!uI,!v4+j!s_'oQ!us-!tF-!x07!w},aQ!t84!#r`0!s$'S>n!$>3C=6!$tY1;v!s,%!$uZ%zO4S>o!#_&C!$q{|Q;}!#S]&!#s=D!#`C@:!su0O7O8S>p!#sgZ0!#sgQ!#_&%DO2S>!yD$r!$p?2;}Q:MO3!$p<$>s!#t3'!#sfY!teF=:!$?1$>t!$o2M!$j~$!$?d'O7S>u!tqD!$nOq!yMC!uD/S>v!#v5$=dO7S>w!#wUq!$ofA!vy&!$o['>x!#wg=R!srH!$o,'>y!wE%z!#gwY=;Q<YO7S>{!sgZ>vQ<_O7S>|!}RC!wwF!$5F+PO3S>!}]'S>~!v4B}!#Ne0<O3S?0!#hl/!$luN!s+$!#zE4[!s+$\!s+$!#zQW!s%%<b!#H\%<cQ1df6!%8I0?1Q!$l5&!#x[$5D!#zU+H!$k:&S?!#I\+<jQ!$jL&!#?v$f7O2Q!$j?&;Q!$j4$S?3!#zF%=!#j4%<o!#k/$?4!#zQ,>Q1^Q?4!#zQ'S?5!#zT/8!#zT%f@O2S?6!tB,:O2fBO2S?7!#Gn/9!#Gn$?8!#BM$?8!#GU%5gO2S?9!#kO5!s+M!$k8d3U!$j~'Q4>O2S?:!u1&!s4%;Q<s!$j~LYp+05]p+069ODS?!#TL$!#{aqO!$hZ$!#{c~!#{ci!#U6R91O2S?=Q5S!#U6$f!#U6>L!#U6AM!#U60OQ9sQ:0Q5F!$E3~!$E3~!$E3~>qO3S?>!#6k&??!sdA?>!$E3`5DO2S?@O2S?A!~r$@!$E3~!$E3~?B!uP%!y^$5F!#59$5F!$E3EJO2S?C!$1_$?D!$E31?C!#63%EO!#wY6O!{B1PQ9r!#[x&MO2S?F!$E3+!#[{+MQ5U!#[p+!sN$G!$E3,?H!#[s&!sA$I!$E3/?G!#7c%G!$E30?J!#[y&!s[$K!$E3/!s[%^Q?G!$E30?L!#\#&!s[$M!$Dc+5U!$E3-?N!#\,&!sN$O!sN,?G!#\0,S?P!s_$!s=$1!$E3~!$E3~!$E3S!$B~,!$A{D!$A8~!#B]$r!$A&2?Q!s`+!$=n~!$=n6!$=N35DO2Q!$==,?RQ!$;5fQ!$:Z~!$:Z~!$:Zo?D!$,;-!#4`9P!#4`0QQ9q!$:Z55F!$:Z1?B!$:ZOJ!$:ZXQ!tk1TQ9p!#lg-!&Cn-CO1!s0,f7!#lr%!sB-!$-v'!$a9&!$-v~!$-vm=yQ!$,P$!u-$!$,P~!$,Pr!wB+=}!#pP$!s8/!$,,0!s?'O2S?SQ1d!sc2S?T!#lG$!sC3>3O2S?U!#l8$?SQ?T!s+$UQ>6!s/$S!#l8%?S!#l8D!y^6!$&D&!tm,!$+;$Q!$#^~!$#^3>EQ>FQ>GQ!#~J~!#~Jq>!$d>'?V!#aQ,!#}$TkO2S?WO2Q!#|k4!w\$!#|k%T!#|k~!#|kdpB213M!s+$!#|SU>PQ44!#|HES!#N8AT!#|H3o!#|H0UQ9n!#|H/!0Q}%!#8N$3P!#|H&F!#6M+5F!$>>~!$>>~!$>>L?>Q;~Q!#ND'!{#F!#G3$@Q?@!$>=&!%}l~!%}lq!#KO$!$%,'FQ>S!#7T%6k!#M\%>SO2S?!#|\%!s<,ZO2S?Y!#74$6kQ?X!s+$YQ>6Q6k!s%$Ap-0Q6k!#74D!z3$!$'1&F!#|F+]!$7W~!$7W2!z#@>^Q>_Q>`Q>a!#6w~!#6wL!%+M33KO1O3S?Z!#72'[O7S?\!#g4e!{s-!#W6D!#fm/!#8MK^Q:W!4cM$?]O2S?^!#cC/1!#WR%_O2S?`Q1dQ?_Q!#c;1!},+p+05lO2S?a!t:$!#8s~!#8s~!#8s??=!v0$!#`,CI!#8sAU!#8s0WQ9m!#8a/!&em,CO1!s0,f8!#HB&!sB,!#HB'!%'\&!#HB~!#HBv!u-$!#HB~!#HBr!wB+!#HB'!s8-!#HB0!s?'O2S?bQ1d!sc2S?c!#HB%!sC2!#HB$d!#HB%bQ?c!s+$dQ>6!s/$b!#HB&b!#HBE!y^5!#HB&!tm,!#HB~!#HB~!#HB~!#HB6<\!#86'e!#HB_vO2S?f!#HB7!w\$!#HB%Q!#HB~!#HB~!#HBI!#6M&!#HB?V!#6MAW!#6M0YQ9l!$kE~!$kEi!zxmzQ?eO7S?g!$0^IMQ!%sV'1j!//J'!%X,H!#bM&]f1Q?fO2S?hQ1^f1!sp$!#b-3]!%em$!#5a'^O1O2!s2,p+07OO!%X/~!%X/iQ1^!#ny&VO2!s1'X!#`|7Y!zL1\Q9k!#=s-!,<;&Q7pp+01a!#=h%7p!#=a+7p!$Lx37p!&Fj%p!#JS'!s1$Q:lQ4}!$LZ14}!$LZ/!sF&S?i!sj%!s6+j!$LZ0!sn+!$LZ,?!/B9%?j!$LZ3!sU+!$LZ,!sU%^Q?j!$LZ3!sU+!$L8&?i!$LZ1!sH5jQ4}!sH+?i!s:&1!$LZ~!$LZQfFO2S?kQ1df!#Np&l!#=i%!s;'ZO2S?m!#=a%kQ?l!s+$mQ>6!s/$!#No&?!#NoDfFf!#Nm%f!#Nl9!$I`^!#N&,!$1;D!$AM,!$@if!$?&~!$?&0:ZO3S?nQ;~Q!$>^M!$=5f!$;}D!$9|D!$9]D!$9>D!#@wH!#P^,S?o!$8P~!$8PW!$8534|O2Q!$7|3?3Q?5Q?6Q!$6U,f9O2Q1df9Q!$6>~!$6>DQ!$58~!$58~!$58~!$588?=Q52!#S~E[O2S?p!#DZ?\!#=40^Q9jQ:0Q4}!$50~!$50~!$50R:\!~]B[!$4MV:^Q1dQ:]!$49~!$49~?q!u<$_Q1dQ4}!$40E!z%$r!$40%s!$402r!$40%t!#DP7^!zB1_Q9i!#CN&MO2S?u!$40+!#CQ+M!#D2'!sN+!&`--?w!#CI&!sA$x!$400!/`#%?v!$401y!#CO&!s[$z!$400!$$f%?!&_w1?{!#CU&!s[$|!&c\,p!$40/}!#C[&!sN$~!$40,v!#C^,S@0!#F{%?!#C7$!$40~!$40~!$40~!$40~!wA$n!$402@1!s`+!$40~!$40G4|!$400@2!$40~!$40~!$40~!$40Zs!$40/!#4`8_!#4`0`Q9h!$4054}!$402q!$40H?p!$4$V`!#|Y3g!#|Y0aQ9f!#T%-!2Vh&!tw%3h!#T%%4}!z7$!#6n%!%;q~!%;q~!%;qM[Q;~!%Dl+!#|YJ:]Q:]!#|Y~!#|Y|4}!#Y+'!s1$!#Tp%:@!#>,%>SO2S@!+,6%!s<,ZO2S@4!#Th$:@Q@3!s+$4Q>6Q:@Q:@!#Th%:@!#kKD!#E6$!#Zj$4}!#|Y~!#|Y~!#|YW!#{Rg!'1#+@5!#F>F!#{UQ!#{?34|O2S@6O2S@7Q1dQ@6!#{?5Q!#{2~!#{2~!#{2I4w!#N2EZ!#kcAa!#7L0cQ9e!#7:/!'b[/!s/+f9!#7C%!s@+!#46'!sI+!#{-~!#{-t!'e6'!#62~!#62m!w?+!#68&!s7-!#{'/!uO+2S@8Q1d!s`1S@9!#6U$!sB3ZO2S@:!#6[$@8Q@9!s+$:Q>6!s/$8!#6[%@8!#6[D!yT4!%E?&!th+!#6m~!#6m{!#^D>!%+{2!&xL,1gO2S@;Q;b!%+V+\Q;lO3S@<!%%_'!%$}&!%$l==6f5!%$f,5!%tb2!sC1!s2+!&w_9!&@i$3O2S@=!sa;!t23y!t2=O4S@>!#v/Y!#9f@y!s+$2O2S@?Q!&sQ'18O2S@@!#9|'AQ=cO7S@B!#NXB!#;:]!#Lp$?O2S@C!tG+DQ<=O7S@E!tG~!tG$45O2S@F!#DT&<OO7S@G!tDz6{!&S_,@H!#l;F:M!&u<&7Q@@O3!%dC$!$<7+@I!%fe[>vQ<R!sd-!#iw-!#io]!#Rl6!#i`>]Q1^Q6!4rn$@Jf!wV$K!#i>+!s6$Lf7O2S@MQ1]Q@Lf9O2S@N!#Zc%1bf3O!%v4&3Q22Q1gf!6>9%MO2S@O!#7A$<cf!3ln$Q@LQ1df5!#j8J!#ixB!#T%5!$y+$3\Q3`Q67!42^,!&=t%p,1S!0JL,!#7i&p+036p+05`p+05dp+05h!$>p$!#;}$!$Pb~!$Pb~!$PbC|!#BaEb!#BaAc!#Ba0!'e^'!$/K~!$/K~!$/KV@HQ<zO7S@P!~r,!''2U!%h5$!''2,!$/\Q!}M&0O!~4&Q!x?%f1Q1bO3!&rV'!|p4]f0Q3Y!{u/5f!$/_~!$/_k!'CT'!#jV%bO2Q=GO3O1!ze4dO4eg03mBS@R!zj%O2O6!s$Wg03mcS@!t,0!'p$%~Q9~O3O4S@TeQ@Tg03o0!s?$!sS'EQ=BO!'xk%!|:$!s/%!'oD'!'oo'!'p:'!'pL'!'py'!'q>&!'qi'!'rO+!'r|'U!sn4!'t+'!'t_'!'u4'!'uQ&!'u|'!s\,!'w/'!'xB'!'x_&!'y4+;!s\4!'zs%Q!'{M&Q8~!~t'!%FA2!s$IS@Uf0O4Q@!vf/Q@UO4S@VeQ@Vg040DS@W!x}$!+Yu%7IQ7CO2S@X!-%867IQ7GO2S@YQ8CO3S@Z!sG6MO2S@[Q8DO3S@\!sG6QO2S@]Q8EO3S@^!sG6ZO2S@_Q8FO3S@`!sG6eO2S@aQ8GO3S@b!sG6iO2S@cQ8HO3S@d!sG6nO2S@eQ8IO3S@f!sG58JO2S@gQ8KO3S@h!sG52tO2S@iQ85O3S@j!sG6zO2S@kQ86O3S@l!tR6aO2S@mQ8:O3S@n!sG6^O2S@oQ8<O3S@p!sG6?O2S@qQ8>O3S@r!sG6VO2S@sQ8AO3S@t!sG6yO2S@uQ7|O3S@v!sG6~O2S@wQ81O3S@x!u]6uO2S@yQ1T!&U,%!13i%S@z!sS6!w^${!sS$X!sS0|!sS5!-8t%[!-8t$@}O2S@~!sa$\!sa/A0Q6PO2SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2SA7O2SA8O2SA9O2SA:O2SA;O2SA<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2p+01SQ@WQ@ZQABp+01O!s4$\QAAp+01K!s4$^QA@p+01G!s4$`QA?p+01C!s4$bQA>f~!s1$dQA=fz!s1$fQA<fv!s1$hQA;fu!s1$jQA:fq!s1$lQA9fm!s1$nQA8fi!s1$pQA7fe!s1$rQA6fa!s1$tQA5f`!s1$vQA4f\!s1$xQA3f[!s1$zQA2p+07>!s4$|QA1p+07=Q@WQ!v`$p+07<Q1R!#O0$!s$E!wv,@XQ1TQ!&\i'I!&\iVEO!&\io!su,!$oU$!s6-U!s62X!s62!yr'Q!&\iSACQ8y!+F72@Y!v;&AC!+0L,wO!zk$D!sT4[!sT,9K!sD4]!sr63e!sr%E!sT4_!sr-8!sD4a!tf7J!sr%F!sT4c!sT687!sT%G!sT4e!t&7^!sT%H!sT4g!tv-!+Io3@i!sD-9!sD4k!t8-]QAF!+0k$AI!sO4m!sO1G!sO&J!sO4o!sO1H!sO&!wS5q!sO1E!sO&L!sO4s!sO1D!sO&M!sO4u!vU0AI!xq$SAN!sO4w!v~1z!sO&O!sO4y!sO-!+5u$RO1SAPO1SAQ!sT4{!sT3!sO%!sY$S!sT4~!sT4!sO$TO1SAU!sT&6PO2!s$ISAVeQAVeg040_QAC!#8~%KQ2LQ1ng041mSAWO2SAX!0XJ%AWQ74Q8yO4Q2KQ!s=0FQAD!s=6LQ9K!s=6PQAE!s=6YQ98!s=6dQAF!s=6hQAG!s=6mQAH!s=51gQ91!s=52sQ99!s=6yQAI!s=55;QAJ!tA6]QA!u\65HQAL!sT6UQAM!s=6xQAN!s=6}QAO!uE6QQAQ!s=6WQAS!s=6[QAUO4Q2VQAXO!#FZKSAYO3SAZeQAZQ@WQ1]!'=M$!#WD$!'J6R!s%~Q12Q8MO!'JD@A[!sGA!s$ESA\O1SA]O2SA^!#[q$1!#v-'UO2SA_Q1dQ2UQ!sJ%`O2SA!6W:&3{!vX$!#<w%1!|f$bO2SAc!sn0!#=2$F!#7_$dQ!$iF'FO1!$cu$AeO2SA!6Vf&!#mf1!tF%gO2SAh!s}1qO2SAi!sv$qQ8NO2SAjO2SAk!tm'^!so$A!so0lO2SAm!sH'[!sH$@!sH0nO2SAo!t91tO2SAp!t9$t!t9&!tL$r!sM1c!u_-s!sT$!s8'Q1OQA[O1SA!sq$uO2SAv!sc1m!sc-wQ!%6$'FO1Q!s[%xO2SAy!s[1U!s[-z!s[$U!t@-11Q!9&J%A{O2SA|O2SA}!sh1X!sh-~!sh$X!tE0B0O2SB1!s[1\!s[,B!%x=$\!s[13O2SB4!#Gy$B5O2SB6O2SB7O2SB8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2Q@WQ3PQA^!#xX~!#xXc<|Q!'<K1m!#Za~!#Zak!$j%~!$j%~!$j%Y[O7SBA!$A-H!$X:$!#s9$!~u$B!$A9&SBC!$j/U!si$D!&9G$A]!$j/93P!yV~!yVuO4Q@WQAaQB@!s/$_QA`!yj~!yj~!yjY!yW@<IQ!'J2/BE!#hu$BF!z?I!%vg%!'9T$M!'_W$BG!$qHOSBH!#hm,^Q4;f0O2SBIf1O2SBJ!#7s&ef1!&Z=$BK!zW7SBLf0Q3N!&Yk$!-LO$!t;$!#53~!#53~!#53~!#53~!#53>!#4{B!#|//BMO7SBN!zGIBGQ6{Q!#5U'!#5RT1^f0!#z5$BOO2SBPQ1dQBK!#5]<!zi$!z+$O2SBQ!z6~!z6v!#5k%cQB?Q@WQ3{QAb!#@K~!#@Kl|!1Ey'!/Al$!uF$!~B~!~B~!~B~!~B~!~Bf!'{}%q!%'B+7!#@~T1W!%+%]!%t=$qO!&Xf$f1!st$!#@|8{!z/~!z/y!~;&fQB>!s/$dQAe!~;~!~;m!#Sz'a!#Sz%!s5,p+07!~L~!~L~!~L~!~L~!~L1!%6Y,?e!||P?h!|n&vO!%5uDa!%5u,!xb~!xbt!}#&hQB=Q@WQ@8QAg!xv~!xv~!xvB!$4+,!'l~J!t:&@QQ=!$2uGi!~C~!~C~!~C~!~CU!$N8S@;Q;eO3Q!$Mw>!$KuD!$JkD!$IlD!$Hp[<RQ!$GXa!+3_-BC!$GX{B!%2CE@KQ@MQ@N!&B`$!$Ff,=!#@>$5!#K]0!$F^m!s+$!&@j%3W!$FgX7p+05ap+05e!~0$!#[q$!}o%!#7n~!#7njkQB<!s/$iQAj!#[q~!#[q~!#[qs6|!#[q/Q<z!#I+J!#[k16|O3SBR!#U='S!$EZS!,Jt'!$E_&!#[j-!,M''SBTO2SBU!#9l78O!,KF+fY!#PU~!#PU~!#PU~!#PU~!#PUn8NO2SBV!#PXQBRQ6{Q!s]+SBW!#PSY8N!#PS%QBT!tZ&X!z09L!z0~!z0x!#5e%mQB;Q@WQ3^QAl!#[k~!#[kl!6Qe+p!/`=$!uG$!#E%~!#E%~!#E%~!#E%SQ!#D{G[O3SBY!s='gQ;lO3!$l&H!$jB%f4Q=6!$kQ9@=!'aN;BZf4!$lV2!sF0[!s5/O4SB\O4!#;t}!$kB$VO2SB!'L_'!+&+/!tAQ=c!$h$RB]O!$h$2!tLE!$kc[>v!'`H0BCO8SB^!#Gn]!$hBO!#>Y/1!'^s&]f6Q!$gj$!7bh%f2O!$gj&!$g]&f8!s0+:!#H1$4!#H1,SB_!#H-Q!$g`?^Q8O!#Gn1!,d9'!#4f&fY!#Gk0mO!#4f$!#9#~!#9#joQB:Q@WQ3[QAn!#9#~!#9#l!7i^+!w8$!#9#~!#9#~!#9#~!#9#vBYQ!$}jS!#8I;`f1Q!#7u]@A!#7@^@D!$|?$Ba!#WfZ=!#Wf0!#64~!#642@J!#6$%Q=gf6!#62$8!#62%2!#62%3!#62-!#5fm[!#V_1!#VV2@!#VV;!#5i~!#5irrQB9!s/$pQAq!#VQ~!#VQ~!#VQs!%,w%!#VQ8!#UnW62!#Ui'!#UO967!yt,!yk$!#UR~!#UR~!#UR~!#UR~!#URn66!$#%6!#Tz[!su$2Q!#To963!yP~!yP{!#4-%vQB8!s/$sQAu!#~J~!#~Joc!#~J'lO2!s5,p+07V!}m~!}m~!}m~!}m~!}mJ>J!$1>VAt!}z+SBb!}pU>M!$1:&!$TB$c!}s8!$Wa-!$#M%!ye~!yey!~&&yQB7!s/$wQAx!~&~!~&qm!~&+kO2!s5,p+07U!~&~!~&~!~&~!~&~!~&J!&j1/!}MKSBd!}P/?WO2Q!}F7SBe!}I,m!}I-!y+~!y+y!}I&}QB6!s/$zQA|!#y$~!#y$~!#y$t!$BF$_O2!#I]=!$2fQ!#`r%_!#I]'!$2t91^!$gJ%aO1Q1aO2!s5,p+07W!#Il~!#Il~!#Il~!#Il~!#Iln1a!$Io_A{!$Iob!:qI&df1!st$!z@<_!z4,!z@~!z@}!#55$B1QB5Q@WQA~QB0!#?X~!#?XoX!#?X0X!wC-Q!~]~!~]~!~]~!~]RQBdQ!#=[-X!{L-!w/~!w/y!{L&4Q6P!s/$2QB3!{L~!{Lq\!{L1\!wC-P!{L~!{L~!{L~!{Lb\!{L-!w/~!w/yO4!%EGA!%%2-g043;SBf!%E=%J!%E=VF!%E=pF!%E=1F!%E=1F!%E=1F!%E=1F!%E=VBgQ8vO2SBhO!$7J$hQA]!#~u&!%+W'BfQBgQ90O2SBi!sO&i!sO>?O2SB!&aP%Bj!$bh$!sO8@O2SBk!sO&kQ!;-J,!sO2AO2SB!314%Bl!tI>BO2SBm!sO&m!$9t'!sO5CO2SBn!sO&n!sx>DO2SBo!sO&o!sO>EO2SB!-+c%Bp!tI>FO2SBq!sO&q!#[g$!sO8RO2SBr!sO&r!sO=APO2SB!-<y%Bs!#D0$!sO8!sx$t!sO&t!sx>TO2SBu!sO&u!sO'!%Ba@SBveQBveg044EQBgQ!%BP$6?Q1nO2SBwQ2N!+-5%8vQA]O4SBxQ2KQ!s@/90!s@&y!s@4?Q1WO4SBz!s@4@Q1vO4SB{!s@4A!st&|!s@4BQ8NO4SB}!s@4C!sZ&~!s@4D!s@%C0!s@4E!st%C1!s@4FQAtO4SC2!s@4R!s@&3!s@3APQA{O4SC4!s@4!sZ'5!s@4T!s@&6Q2VQBwO1SC7!~g?SC8O2SC9eQC9Q1RQ6PeQ6Peg045T!#5m%K!#5mVG!#5mpG!#5m1G!#5m1G!#5m1G!#5m1G!#5mUQC7O2SC:eQC:Q@Wg046cSC;!%d$%I!v<&L!v<WH!v<qH!v<2H!v<2H!v<2H!v<2H!v<VSC<Q2Ng0481SC=Q2oQ92Q2|O4SC>O4SC?Q1]Q!vL-!sU$Q!sP%8}!sP&@O4SCA!sP?|!sP&BO4SCC!sP>9:!sP&DO4SCE!sP?N!sP&FO4SCG!sP?]!sP&HO4SCI!tv?\Q!-gb%zO3SCJQ70O4SCKO4SCL!s^A8wQ5J!%K5,1Q2P!%H`'CMO3SCN!su&OO4SCP!%B#$CQO2SCRO2SCSO2SCTO2SCUO2SCV!%Aa$!#7o$2]O2SC!s4$7qQ?9O2!#Yf~!#Yf~!#Yf?!%6HP!$D/$BGQ<\O3SCX!#qO&CY!#g$ICZ!tx&!%67'2\QBK!%L0$C[O2SC\!#g75C]!%6;03!#Gx~!#GxjSC!%H?~!%H?/J!+$C'C_!+D4+5g!#?g$1b!z~$!$6L-SC`!+D4/5g!+D43Ca!+D4/?!3F_2Cb!zi~!zi8!%6jI!zc+=sO3SCcQ:N!&Kw,!#`aNB!905%QBK!+rz$Cd!u~3!#`_+!%6b,5O3SC!&]v$!z`~!z`c!&0H2!#FC+!&kN$C<!+%+$Cf!}U&!yv$h!v1&Cf!+s|$!&4z$eg049=SCi!s\$2O2eQ2op-0g04:HSCj!#7\%C>O3g04:eSCk!#7},g04;oSCl!sL-SCmO4Q!sv%CmO2n010!s#$20101eQC?eQ@WQCAQCVQ@WQ:@Q!-SQ$!#7P~!#7P~!#7PC!,ic,@5!{,P<~Q@7!zr8!%Sr+oO3SC!&e,$!#[V~!#[V~!#[VnC_QC`QCaQ!#5<~!#5<8!%SbJb!#5-]DQ!$WX&52!}z&!y69!%SR&61O3SC!&k7$!#5%~!#5%~!#5%$8wO2SCp!,%_%!#4{&p!v#,O2e!#3~%8}!#4v'Q!#4q+@O3Q!#4l/Q!#4g+@O3SCq!#4g+q!#4g5A!#4g$CQCU!#ED+80!tZ+7tQ8{!tZ&!#4w~!#4wi!{K6!$e@01Q=7!$S<D!s=:!$xGF!&PD&!$RxB!srG8!sr3<yO8SCr!'9zD!$c9<!,4A/>~O!,2kY!{-'f1!+m;$!-z|+f2O2SCs!#C`&t!s/%Q1]QCs!&Ki&!sa%!+#i%!%'a2!~Q'X!#8g1Q7tfI!#8l$!,27-!#8i~!#8i^:mQ:qQ:sQ:tQ:vQ:xQ:zQ:{Q:}Q!-em1!'%<~!'%<z!#:1E!%1m1!yR-!$^b4!+b]'a!+`|3fQ;[!#W_%!-X3>!+`='[!-Wl,!-Y+&Cu!t7&Cu!$_`+!$_b,!'Emf!-OmD!-M\C!+ZVF!-G&C!+YFQYQ!+Xq?_Q!+XD$!#3wY!,v%<=O6SCv!$/9J!-EH$!#?F'SCwO!'E8~!'E8,i3O4__p6pB013O!{:H<bQ<dQ<fQ1LQ1nf6!&OU$!+Ug$;!#@z%6!,QN$Cx!+Uf,<Q1^QCx!,Q9+!sY%>Q!,BU'6Q4;O!,w?$SCy!sa-?!sa$y!,Qt/<pfA!#6m$<q!#Sy3!s+D!#7+0!'F/SpB113O!,xG$?:Q?;Q!-AD'U!'83$CzfAfUf@p!+UD'VfFfZf[p+03Kp+05\p!&[J'O!#7b$!#8@$!,CQu!'1@~!'1@p!#Du8zO2SC{!y#+!#Du${!#CA+!#Du,|!#Du6B!#Du=BO3SC|!#Du+|!#Du5C!#Du$EQCT!#c;,\Q8!+^-$SC}!te+84!#E$~!#E$bGQ:H!#E-$!$r29!#E47!%'Z8B[!,ek1!sU'B`f4QBZO4O4SC~!#Ec|=a!#Do2!#Dj]!#egF!&o'$P!3oq+!$skF!$sL[>vQ<=!#FL3O8SD0!$sQg!#818!#Fw+4!&j}$!#Fa'=hQ!$s\$7!#7#$=g!'V=$!sX'4!#Fn8000SD1!#6wE!-/z2!&jz'!%K6884f2p+05cp+05g!#G_$!#5C$!#G_~!#G_d=QQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ!,u4~!,u4~!,u4,!#G_d!%9>2!,t[7!,$@-SD!,${&D!,$J/SD!%#d8B`!#4d1=^O4SD!#S<C!'K@D!,qUD!,onD!'d#O!#DV&SD5O!'K^t!#DAF=iQ!,nj%]f7Q1^Q=m!#C>,8!s8&!#Cy1:Q1^Q<h!sO-;!s8&!#Cg-=n!%X1$^Q=o!#Cg9SD6!#C^K!#CRSCzfU!#CD-!#CB$!#C=/?SD!-=4qp!#C@~!#C@~!#C@899O2SD8!#C@0D8!#C@69:!#C@6D!#C@=DO3SD9!#C@'D9!#C@5E!#C@$GQCS!#C@+5V!tZ+5U!#a7~!#a7o!#C5E!#BL~>r!#BL?!#?{~?`!#?l+!#?1v5Uf4!#?1~!#?1z?FQ?HQ?IQ?JQ?KQ?LQ?MQ?NQ?OQ!+o2~!+o2~!+o2,!#?1d!#>?,!#=uf!+nH,!#<^~!#<^B?RQ!#;=lQ!#:_~!#:_~!#:_~!#:_-JO2SD:!#:_1:!#:_7N!#:_6F!#:_=FO3SD;!#:_+;!#:_5G!#:_$IQCR!#Vy/7!'a^$SD<!te+7p!#:j~!#:j+?Q:A!#:p%!#:j]Q!#:d;!#u%2!%Iq7!-=|-!s21!sO/@=!sO;O4!#u~~?n!#WAm@DQ=9!#hr[>v!#WM0!#VE&!#4kQ!#4e&!x&2@7Q!#uZ-!#uy$3O2SD=!%Jf&D=!%Jf$!#U~&3!#U~;!#4w9!#4q%!#=^+!#=R-7pf;!#=M,!uA%!#=M~!#=MeuQ?wQ?xQ?yQ?zQ?{Q?|Q?}Q?~Q!'xO~!'xO~!'xO,!#=M~!#=MW!'we,!#=M~!#=MB@2!#=M~!#=M~!#=M~!#=Mz[O2SD>!#=M1>!#=M7]!#=M6H!#=M=HO3SD?!#=M+?!#=M5I!#=M$LQCQQ!&vs$!$QU$5{!tM&!u''vQ5zO2SD@Q!4`Z%4<LSD!'Lm&IQ1TQ2]O1SDB!'Lh$70O3SDC!#Qd~!#Qd/!$<KcQ1!%,1mBEQBM!#:k,!sM:CY!$K<I!,^E%!wH$DO3SDE!$=?0!+loJBIQB!&6X%C\Q!$KN+!t#$F!xa&!~U/f0!$KG,!t+%!$=A~!$=AoQ@WQD@QDC!$x>~!$x>c!z23!#D$%!z7+!$&o@\Q:NQDD!#CL&!xr:QD@f0!s1$!#?X~!#?Xcg04=LSDG!#3['!0\+$!$XA~!$XA/!$Ho~!$HoA!$W,OCXQ;}O3SDH!$H}USDI!tu&!$W0'C[!+Y|$!$I%8SDJQ!$Vw~!$VwvQ6;g04>aSDK!0F{'2f!#IT%!0`+%5HO2SDL!4o>+DKQ3hQ1^g04?;SD!4jF+!sX'6C!,|e,!#3[~!#3[~!#3[D!&+6$!,sG+!#3[;L!#3[&SD!w>%!%,]~!%,]a=!#@W%2]!3&'$f0O2SDOO2Q1dQDOQ2\Q2]Q>QO2SD!#O]$!2s,$g04?]SDQ!se31O2SDRO2SDS!sh$RQDPO2SD!,AH%!s<+!s~%!z&%UO2O2SDVQ>5QDSQDT!sM3!'{m,5HO1SDWO2SDXO2Q>7QDSO1!'|C@DRQDR!'|7%!tj%YQDPQDX!--$9\Q!--$D\!sS&!-Dq5\!-Dq9DZQ2]Q2]!-Cd&]O2SD[Q>QQDWQ>\OBSD\O<O6f0O4QDV!|W~!|We!vH&!|]2!-]uD!$14VCXQ:NQ<!'we'!#>8@FQ6{QDH!#D0'SD]!#EEB!swA!'$_'IO3SD^!tZT!#::$D^!sg&_!#ErK!s+$X!w1&!|u&\Q1ef0!'%3$D`!$gR$Da!&Lf$df1Q2\QDa!|e&b!|e%!'@%$^Q=tf2!sM%2Q=u!#FO2!#Q~$f0!}}&MO2SDd!#|%$K!$r_~!$r_ji3P3Hx!#Q$$PO2i3Q2Hx!}/$Q!}i%O8!%;_,!$jx/z!#Pb'Q1]Q!#O0&Q!#O'0CgO1g04@DSDeQ1eQ5z!%7i$1!#O:%!#QI%!#Q%0JO4!#QQ4K!#QQ=KO3SDf!#QQ+f!#QQ5L!#QQ$P!%Fa%1]Q:4!uD%p,1SQCM!uE01^Q5J!s;$SDg!uP58G!,#W$!#QM$h!#QM~!#QM~!#QMJ!+B_h!&B8&!#Q4%JO2SDiO3SDj!$O#&Dk!#F-F!si+!we%l!&B{%!+C6a!t^%mO2SD!0HC&1!y+/!#Q}2!$hB&!#Q|~!#Q|zgQDh!#EG~!#EG~!#EGDDiQ:NQDl!#EGCg!#Q|~!#Q|jQ!#Qw,!0}d$!$k7~!$k7h!$y0_Dk!#Q0Jo!t=&<~QDn!#Px6pQ!$x~~!$x~~!$x~~!$x~~!$x~`!#Cy$j!'4L&4O2SDqO3SDr!#W@Ws!#W@&!$yB%QDm!s{$!#W@;tQ!$y6~!$y6vQ6;Q!#W;-b!#W;0!va%u!#W;4Q!#W69bQ24Q>B!#W6~!#W6~!#W6LDq!#8mCu!#W6+!#r?$!#W6~!#W6i7zQ!#W+07zQ={O2SDw!#W+%6Pf1Q!#W#'7z!#U1%x!#Vu&wO2SDy!#IK%x!#VN+7zQ!;\u&SDzQ>5QDxQDy!sJ3!#UC-4O1SD!tK$|!#Vr%xO!#VrGDYQDwQD|!#Vg_DZQ7zQ7z!,@N&zO2Q={QD{Q>COB!#V0+z!#V0~!#V0~!#V0sDj!#V0T!$F]&!#tLD!#8I@M!#UwTT!#Ui`f0!#Ij%}!#U^0}!#64%~!#Or+f1!#UZ+2\f1!$q]$E0!#Ud;Ddp,1S!#UY~!#UYlp!#UR%!#UL;!$#K'Cp!vP%E1O!%3\,!#S@1!#S561TQE1O1Q!#UZ$CM!sm$!#UZ@N!#UZ6O!#UZ=OO3SE2!#UZ'E2!#UZ5Pe!%lo5g04@d!sz/!%br$!s}$O2SE3QC>Q2KQE3QC@!s/'B!s/'D!s/'F!s/'H!s/'K!s/'OQ2VQE3!%Y74SE4O4SE5eQE5Q8QQ2LQ2LQAWQ1nO2SE6Q6?O2SE7QE7Q2LQ!s7$p-0f0!sM+p-0f1g04B3SE8!1TK&NQ1=Q6?Q!/k'1R!%\|VN!%\|pN!%\|1N!%\|1N!%\|1N!%\|1N!%\|Uf1O2!/1U$f!//[%R1si3S1kn200113J00012113R13Si3T1a!s?&T!s?'J13L!|-$TSE9Q2N!wQ%Q2N!wL%!%Z~$O4Q2fO4SE:!xg$7!sN68wQ5JO4Q2bO4SE;!sN=zQ5PO4!,$[+SE<!sS<99!sS4=!tP?7r!tP+>!s{=1Q5S!uH+?!sN=J!tK4@!tK?44!tK+A!tK@D!tK+B!vm@D!sv+C!sv@2!sv+D!sN=[!uC4E!s{?4w!s{+F!uk@|!sN+G!~j$7O1SEHO3SEIO3SEJO3SEKO3SELO3SEMO3SENO3SEOO3SEPO3SEQO3SERO3SESO3SETO3SEUg04C>SEVg04Da!~\&!;a&%SEWg04EiSEX!s?&4>Q4;!$%:%>Qf0!#q:&QO2SEY!#A;&!#A/$!#@{K!#@c@DNi3U6__sat9pB213Ui3V7!s6$!0A=$3Vi3W!s7&!$:g$Wi3X!s7&!$:r$Xi3Y!s7&3!s7$Yi3Z!s7&!$;&$Zi3[!s7&!$;5$[i3\!s7&!$;@$\i3]!s7&!$;K$]i3^!s7&!$;V$^i3_!s7&!tx%_i3`!s7%!$<>%`i3a!s7&!tx%!+}P$KSEZ!vZx!#Sp@!#CeW^Q:NQ!%cX'!sSBHQ:NQ!#q,,!$7wG1^!#pw$4;O2SE[QDa!#>h$DbQ2\QE[!s?&\O!,Hp/2sp!+zr-3U!s+$V!s+$!#RR$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`p!wh-O:i3b4FRfv!s<$bQ!#;pCM!#;pVI!#;ppI!#;p1I!#;p1I!#;p1I!#;p1I!#;pUSE]!%^N$E^!#q]%Q2fO4O2SE_eQ!s&'8QQE7QE9QE;QETQ!#3g&!vF$3S!#c'%={g04G:SE`!#3n%={O2SEa!#3nxv!yNwSEb!~8~!~8o!#MT$!#pV+E!'4SA!#_6$!#MW'SEd!-a:ND}O2SEe!~6$~Q:WO2SEf!~-/!,=,0!~,u!}w?E]!%XM$Eg!#K'%Q2b!{$%heQ!s&'!{$,<QES!{$+Q2\!1+>'MO2SE!/l9$SEjQ2\Q1eQ5LQ1eQ3T!'LP,Ek!sR&lQEiO2!s@/mQ80!#_K'3h!#?<'1SEng04H]SEo!|'&EnO2SEp!z,x!#^ke6|!#^kB!#bR,!ux+!#pl-!}Ruq!11l'!wE$r!,WX'!#7V$!,WY&!w[$!6E'&!sP$s!,WZ,Et!11V'!sB$u!,W[/E!&5F%Es!,W[0Ev!11S'!s\$w!,W\/!s\%^QEs!,W\0Ex!11H'!s\$y!,W5+E!,t7-SEz!11H'!sO${!sO-sp!11H-E|!sa$n!t:$n!%UsM:lQ!zw+}!,[2+Ek!vW-l!,[2$!sN+!15--F0Q:r!sA+F1!vU1~!vU&~!vU1F2Q:u!s[,3!vT1!14v%E!14v1F4Q:y!s[,5!v&-l!vS/F6Q:|!sN,7!sN-~QEk!sN,8!s_$!s=$1!,[2~!,[2~!,[2@Q1n!s%?!%Xk1!/:#+a!%XD,\!#>\%!/9y5c!s_3!/=w5gO!11m9!tJ2!/=U'b!%9n,!sl+\!se,!/<p=!%:H,!/=]5!#5S$O3SF9!':u?!s+0uf:!$oe,:!s=&!,96$:O2!sD/!sF-!sL/8!sL1!sX22!t=1w!sQ>!'NY8!tA79!tA@3!u^6!s^%7O2!,;'/!sj<O4SF:!$r[Y!,{lJ@C!/;W6!%Ix$QO2!12b'1:O2SF;!12b-F<!$iIB!tj;!03RD_!#B^A!tb$7@O2SF=Q6{!%k'+!th%!11BZ!,dkJ!$Ac%O!v`&:SO3Q6|O3!10\6!v]%!14f%2SF?O3QF=!vg0@!vg|!#?R@!%n^$3!#lrH3!w-6A!w-~!w$1P!v{8<FO3Q<3O3SF!+@U,!vk~!vkC!zW&HO2SF!,CG&QCv!te_?!~#VAQFC!yx-!tIC!t#@F;!,5V/!srC!$KBW!0_W,@FQ<I!u2+!%hF:>O6!#uWa>}!$@r+<F!/A5$FD!{qH!s[%FD!~Q%!sl+>}!su'!u?$F?!/Jw$6|O3!/i5,!%ib&SFE!%iohi3c4__x7pB013ci3d4__x8!s4$di3e4__x9!s4$ei3f5__x10!s5$f!se$!%XzF!s%4!1-t'5!#F=&Hf:O2f6!#F0-F!#Ez$f<Q1df:!#Ep1G!,rN+1eQ<l!#L3+!#G7'f5O2f;!sx/H!0?$/;!#xo$;!t$2I!,sP/9!1/g16O2f<O2SFJ!s}'!sz0<!1,\-!so+f;!sg,7!0=g$!sd+!sG%<!%m3$!sn%!/C=$;!/C=&D!$Kg'?8Q2\f!%6c$SFK!#wz'FK!uu1!sN$!sj$!%\h$!2G{,!%,f:!uq$L!sA;!s++!$}_<!%l},3c!s+$d!s+$e!s+$f!$6o$!s+$!0fL/1dfa!wG$!v_&SO2f?fSfZfa!/CH0[fb!/CL$f_f`fffgp+03X!$H`$FSFM!{V$;i3g!#fq%!#g;$gi3h!s7%!$|k%hi3i!s7&!#g;$ii3j!s7&!#i5$ji3k!s7&!#i5$ki3l!s7&!#i5$li3m!s7&!#i5$mi3n!s7&!#i5$ni3o!s7&!#i5$oi3p!s7&!#i5$pi3q!s7&!tx%qi3r!s7%4!tx%!6X}%i3s2r!tF%si3t2q!s2%ti3u3H!~K%3ui3v3H!0hQ%vi3w3H!0hp%wi3x3H!0i7%xi3y3H!10H$3yi3z2r!uX%zi3{2q!s2%{i3|3H!11#$3|i3}3H!11F$3}i3~3H!#jj%~i403H!#k0$40i413H!#kN$4!#\7$!%&/~!%&/j!#],C!0e~6O2SFNeQ!s&'!#]/+=QER!#]/+EjQEmQC}!#\='EnQEoQEpQEqQErQEtQEuQEvQEwQExQEyQEzQE{Q!#Uw1!%d3LE}QF0QF1QF2QF3QF4QF5QF6QF7Q!#SH~!#SH~!#SHs!/iW4n!#SQ6!0Z+1F9O3SFO!#QA'!#MiD!#LGD!#K#D!#IJD!#Gc~!#Gc0<H!#Gc$!#GJ6!#?lj!#?d$!#?\$!#?T$!#?KbFFQFGQFHQ!#=i344O2Q!#=X,!#;?~!#;?4Q!#:K&pB213g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$!%9l$n!s+$o!s+$p!s+$!1=~$!#8w%!s2$s!s+$t!s+$u!s+$!#pw$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#9y$!#7q~!#7q~!#7q5!0S+7O2SFPeQ!s&'!#7q+>QEQ!#u|4s!#u|$QE`QEaQ!#sq~!#sqR!2;RC!$dt$QQDq!#K6%!-H9RV!#E@%:U!$SV$!-HA@!#sG~!#sG1Eg!02|-O2SFQeQ!s&'!x@,?QEPQEVQEWQ!$0,1!02D$>Qf0QEYQ!$+I~!$+Iu!xG%!%=6+SO2O3SFR!#Q<NR!%2&$FS!$+mYE[Q2\QD`!tL$SFT!#K\+T!%24$!$+k~!$+k7!s4$!$+c<E^!/c7-O2SFUeQ!s&'!yI,@QEO!#CV25V!#CVa!%hXL!#CV~!#CV~!#CV~!#CV'!#Bl~!#Bl~!#Blg>q!#Bl~!#Bl~!#Bl85D!#Bl~!#Bl~!#Bl~!#Bl~!#Bl~!#BlGJ!#Bl9VeQ!s&'!#7/+AQEN!#Bl3!/[&$!#Bl~!#Bl[!17PB!~#%=I!#Bl[=L!#<P%=K!#Bl~!#BlX!/QH,O2SFWeQ!s&'!x@,BQEM!#Bl9E!#Bl~!#Bl~!#Bl->qO3SFX!#BdN!%Mh%FY!#BdcDO2SFZ!#Bd+Z!#Bd~!#Bd`D!#Bd/[eQ!s&'!yA,CQEL!~[4!/EC$!~[~!~[]!/|xB!x]%?>!~[\?A!xG&?@!~[~!~[Z!/;a,O2SF\eQ!s&'!x@,DQEK!~[9!/3m$!~[~!~[~!~[,:aO3SF!0|YNF]!~[&^!~[d2O2SF_!~[,_!~[~!~[b2!~[0`eQ!s&'!yA,EQEJ!#NA2D<!#NAb!%yLK!#NA~!#NA~!#NA~!#NA~!#NA~!#NAp:Z!#j/~!#j/~!#j/9|!#NA~!#NA~!#NA~!#NA~!#NA~!#NAG[!#NA9aeQ!s&'!#7/+FQEI!#=J8!-u6$!#dm~!#dm~!#dm04w!#dm$b!#=RNb!#=R%c!#=Rb4wO2SFd!#=R+d!#=R~!#=R_!-kk,O2SFeeQ!s&'!yI,GQEH!#I/3!-k@$>QQE`!yE~!yEX!/9ZC!#pR$[!x]$!#pRW!=Si&:!%kU$!#Td~!#TdT|!x@0feQ!s&'@R!x@%!-M-@g04JASFg!#C1&]Q!${c$E:QEUO3SFhO3SFieQFiQ6AQ6p!${X$FjQFhO2Q1LQFjg04KMSFkQ1xg04LZSFlQ2^!s%NATO1SFmO!-#{>FnQ7!?h4$oQ2|!s/RVQ2!0k61SFoQ2KQ1?QAWO1Q=CQAW!1or,Fp!sD/!s41!sR%9G!$Xs$!s<2L!s<1!s`8S!s`8I!s<8V!s<8[!t4FZ!s`8b!$Y`$!s<&!$sw<SFqg04N4SFrQ2BQAYQC8Q3i!}Y$!$viNJO!$vio!su,!$vi$!s6-U!s62X!s62\!s6+!$viDO2QE4O5O7Q!{f%sdQFsg04OFp,2fxQ1xQFlQFnQFoQFq!v<&E4p+07O!v>QK!v>qK!v>2K!v>2K!v>2K!v>2K!v>ISFtQ8V!$z&$Q!=8d&7LQ2Dg04P!|W$2EO1SFuQ2K!|h$_!%Ql%!s4+!$pp&!s9&9!sB/a!sP0b!sK,V!s/%g04QfQ1vQ8^Q9G!}m$!$Fh%1!$cB&!{R$!s/&AL!st'y!sA'Z!s8'^QAQQ8x!2r_'1SFvO2SFw!sb'O!tX,8c!tX+AU!s/'N!sp,99Q9K!tM,S!sI'D!s8'K!s8'E!s/'M!sA'8!s8'!sJ+J!s/'F!s/'G!s/'H!s/%g04S4Q9bQFv!tD+8_Q8s!v]/8t!s40u!xO%!~[$3!s$aSFxQ2Kg04TBSFyg04UNSFz!'o/%2bQFw!-<Q$FyQFz!'o~%2f!-<h%VQFy!&y|%F{QFmQ!'z`$!'~A'!'~0'!'}w'!'}f'!'}U'!'}D'!'}3'!'|z'!'|i'!'|X'!'|G'!'|6'!'{}'C6Q!'|-12_!'q@%A\!y&%|O!'|l3!{$&Q!sB8`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=873!s=88!u-98!u-98!u-98!u-98!u-98!u-98!u-98g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=%!++>@!s$cQ2KQC=Q92!s/&8}!s/'|!sA':!s/'N!s/']!s/&CJ!s/'NQ2VQC=!#3/&}!t13!%N{$C=O2SF~Q!'|=$!sp%92!uq%!s=28}!s=6N!sT9N!sT8!3c}$!sT5:!s=;!sk8|!sT88|!sT&VQF~!#7G6QF}!um&E7QAWO2SG0Q2N!s4%QEGQ9b!s|%!s=0FQ9Z!s=6E!3^n+!sB4DQ9[!s=6CQ9V!s=6BQ9I!s=6AQ9S!s=6@!tF>?Q9L!s=6>Q9G!s=6=!sp><!sB/VQG0!#;7=9SG1Q@U!#Lr%6AQ2Lg04VZSG2Q6p!-oO$2SG3Q2NQ!s9,Q!s[$O4SG4!#Lx$G3g04Wi!#DL+70!#DO%!#Gk4Ft!#E:%SG5Q!-p[&8QG4O3dQ71g04Y0SG6Q16f0O1Q16f1O!-GW$LQ16f2O1f1f0O!-}z&7;f3!8:=$;f!9_k%SG!'p4%!sI,!+a;$!s/$!1^5$!ss%3O1f!1VG%1000SG8QG7!sB&4O1!t$$!sB&g04YN!@Rj%3f0n20!%Yo&12!s-%0i422b2pB0142i432b1!s2$3pB013LSG9Q!uM4G8pB1142!s+$3pB1!sO$:f0Q1<Q2CQ1TQ2BO1SG;!&=p&BO!3@s&!6E7$2C!uO$Q1<QG;O2O3d!/nY$39f6f5f4f3f2Q=xQFjQFh!s+$!#RP&!%D5$P!%D5VL!#Hc+!#I2f!su,!#I2$!s6-U!s62X!s62\!s6+!%D5RG<f0O3i441l!wm$4f1QFk!{%6G5O7f0O6O!4Qc,1]g04Z2SG=QG<g04[=QG1O1SG>f!9i+&nQ!%aY$2pf0g04\Gg04]UQAYg04^cO2QG>!#I%$|O3SG?!xC$=Q1M!=$$%G@!-q'%Rf!4/d3!tM%_lSG!%b]&MQG<QG!~P$!4408P!#Kp%M!440%!s@%f0Q!-ag$!u;$a6!u;&BO2O1g04b>SGCQG<!s_$g04cK!sG&DO!5[]$O!%p;%pB!40u$!v?/QG=!yy&Q!yyWM!yyqM!yy2M!yy2M!yy2M!yy2M!yyXEQ!y#0!xT+!xK+S!xK8Q!xF+NQGE!xF@!8w+%7N!xF:EQ!x<%QGCQGE!sy&!x,9Q!4:yWT!tO&Q!sx$SGF!4:|aP!4:|+PO!4:|DR!4:|7!@'2$!4:|CP!4:|<P!xf&PO!-k$/!4:|1!tp1!sP1!4:|,!+?u$!4:|9V!~M%G!xt1O2!s$9!wq$!4_o9!}+1S!}+WO!}+qO!}+2O!}+2O!}+2O!}+2O!}+XH!}+CU!}+BPQGH!}+@!6`#%7P!}+:H!}+/!{=&!}+4!wt0T!wtWP!wtqP!wt2P!wt2P!wt2P!wt2P!wtXIQG>!}{'!wt/1M!#CV$Q!|%3!wq0QQGI!wq5GF!wZ+1!wZ'I!wZ/I!sb&!wZ1!#5XX!6^E%7!6^E$SGJ!#5Xa!6^H+7!6^HE7!6^H77!6^HH7!6^H<7!/1J&!6^H?7!6^HH7!6^H>7Z!#5X$K!#5Xc!|\+V!|\WR!|\qR!|\2R!|\2R!|\2R!|\2R!|\VQG>f3!|Y86!&+-$!w6$Y!#5UA!+]N&W!vdWS!vdqS!vd2S!vd2S!vd2S!vd2S!vdVSGL!#8L?W!~O&T!#8L04!#3p&L!#3p-L!sP%!#3p2!wh57!#5C$K!w_>U!w_&X!w_WT!w_qT!w_2T!w_2T!w_2T!w_2T!w_XM!#8:5J!wH+5!wH'M!wH/!#>1$!wH1!#88X\!xg&Y!#88%N!#88aX!#88+X!#88EZ!#887[!#88HX!#88<X!wY&X!#88?X!#88HX!#88>^!#4$4!#85U!|G29!#51,\!#51AX!|P&[!|PWW!|PqW!|P2W!|P2W!|P2W!|P2W!|PXO!#51?[!{H&X!#5108!|g'O!|g/O!sP%!|g1!w4/Y!w4&\!w4WX!w4qX!w42X!w42X!w42X!w42X!w4XP!#4^5N!vu+9!vu'P!vu/P!vY%!vu-!#4\X`!x:&]!#4\%Q!#4\a\!#4\+\!#4\E^!#4\7_!#4\H\!#4\<\!wW&\!#4\?\!#4\H\!#4\>b!#4\g!{t+[!{t&^!{tWZ!{tqZ!{t2Z!{t2Z!{t2Z!{t2Z!{tV!#4#?_!zk&\!#4#0<!|0&!vX%_!vXW[!vXq[!vX2[!vX2[!vX2[!vX2[!vXVSGR!#3#-R!vG%!#3#/!#3g-Q!v]+=!{z$EO1SGSg04dTSGTQG!vj$]QDBg04e\SGU!}-12O3Q8GQGUQ2b!|_$!~Q+!3~&'!sJ$!tI%SGV!&VO+!tT>!x3+`!x3W\!x3q\!x32\!x32\!x32\!x32\!x3XWQFu!x3+W!wK%F{!x39!|%-!;9W%7^!|%1>QGSQ!x=+^QDBQ!x8/]!x8<]!x8:!#5>$ef0O1QGVQG9Q!#t7'FQGS!#t/&E!#t/2F!#t/+S!#t//!#C%&N!sM$E!AEg&<!sj$dO3QGSO3Q=xQ1=QGSQ1=!ux;!5C5%7`!ux1@f0!uw,`!uw3_!uw<_!uw:i451bpB0145f1Q2Ff0O6!ta;!7/0%7_!ta1?!vJ$!tb'_!tb3^!tb<^!tb:!$P<&!&_^~!&_^[BHQ!/4=2JO!&Zl~!&ZliQA_!vv~!vv/!'Ke~!'KenBG!/:s$GXQ!+{lg2TO2SGY!&sK9!+{l0M!yI~!yIj!&sV1!u]%2U!3#Y$!uZ$+07`!#G~Np+07cp+07bp+07aO<g04fYp+07d!sA,Q2]!#3E/!$Sh$GZf0!z}~!z}p!zzB!zX@BGQ!&NI0!$\`C^QD`QDaO!$aq<!yu~!yup!?YM'FO2Q2]O2eSG[Q=xQ6?Q2fQ6?!zB']!2e~'SG\!ue%!&hs$LSG]!y<~!y<~!y<Q!&T2$!2sXI!y<'bf0!y;~!y;~!y;0D!3Z2$!y3$^Q3iQ1@QGZO2g04hCSG_!#3?1O6O8!#4QI!?H7$!#@S$dQDBQGZO3!s6&c!s6'!t#%<g04i!?@&T!#5[$,2HH!s}&e!#Ab2c!{;%`O3SGa!tZ0!s9$b!tZ%!#Aw'c!#Aw-SGcQ7z!#5}~!#5}~!#5}PDjQ;~!&R6+!{gFL!s]$}QD!0x+$!0gN~!0gNq!,'^1C!#<`NQ!y\$QGb!#HL+Gc!#H8$H!yb%!s5$<!#<h$!>@1D7eO8g04kAp+07f!#=A2!/}X$Gdf0Q!#7_-G]Q!}a,dO2Q!}\/e!}\&6!A[YB!{t&f!{t$dO3!tW$l!>lz^!?B9+!t&&g!}E3f!#L%$SGeQ7z!#L+2f!}31fO2SGg!}5~!}5sDoQDp!,:f-6O!#Ek~!#Ekw!yz&b!#>[+7z!#>[,h!#HZ%!#>Y$i!wa~!warsQDt!,99/O!#JN~!#JNzDw!wF$SGje!~]'gO2SGk!~`$bQ!|B%lO6!x6/g04nOSGm!?^QF!}t%O8SGn!xg-!$PJ%g04o^Q!/}E$1nQ3!6@Z$EQ1FO!$YC%2M!sE+p,!>31&!s>1!#_a+3X!sC6@!sC?!#`'&3_!sC6!=UU/!sC3!=Ip/!sC3!=Ga+kO4Q2W!#_c-SGoO3!'=1$g051!1>2&QGo!s;%!#>Z~!#>Z~!#>Z1Ec!#>0DEe!#=}~!#=}~!|M&!x&$7zO2SGpeQGpe!x'~!x'~!x'5d!x'Ff!x'~!x'~!x'+QDwQ:YO2SGqeQGqeO7O5QGmQ!#4W$={O3eQGkQGl!0rR~!0rR/!#_|j!xK6!'Dcx!&UL%!'C@'!,D9/!#`m@!3ux1F!&Pq-!%H9J!,Dl-]Q=!9wu$1^f1!'yG$!#{H%1!%Fd6]f0Q6:Q3lQ3kp+03W!1Qo%!#K'~!#K'pE!#H\EQGeQ8GQGg!#HZ$52GSGr!$'9U!7SK%7!7SKf7!7SK+7!7SKE7!7SK77!7SKH7!7SK<7!7SK%7!7SK?7!7SKH7!7SK>8!7SKcfHQGr!wtM!;^q%7j!#rb0JQ!B+g'!x,_!;_&+7!;_&E7!;_&77!;_&H7!;_&-J!x,+J!tU&\!sI'!w[-1MfJQ2iO2!x40!tw0SGsO1SGt!s]5l!s]%!xA%iO1O1SGu!xD230!$0T%!;_A[!#R$%i!#R$2g!tk%vO3SGw!x_,!xV=l!xV&i!xV1I!xV^!tj&j!tj3h!tj%xO3SGy!xy+h!xy,h!xyFjQGy!xz6k!xzIh!xz-I!xz+I!tV&\!sI'!xC1!0`U%Gz!x}0!t{0SG{!s]7lO2SG|!x},h!x}%}!x}21MfK!$C-,n!y'S!#}'+h!w:$!xl$~!#|w5g!#Wq/H0O2SH1O3SH2Q@W!y8;!69v%7h!y81HQ2FQH2!y9[w!sb$!xp$!6:2+7!68@/SH3O2SH4O<SH!2yy$!#]N@QH2O8SH6!yF0iQGwO3SH7!yI-QH!#7c$O3SH!59D$!=eK4QH2O4SH9!sE$!8?8+QH2O3SH:!yw+!u=$]!}715SH!B/S$gfH!y{+!ua'\!sL'3SH<!yG0H!y~%H=!y~0!v12>!s`%?!s`3lO2SH@!z%,g!z%$HAO3SHB!z+3J!z+-!6;g5SHCO2SHDO2SHEO2SHFO2SHGO2SHHO2SHIO2SHJO2SHKO2SHLO2SHMO2f8Q@WQH5QHMg052a!x|[!zV%NQH4f3g054>Q1CQ1nQ1C!sI'!sN'QH3Q6AQ1!z^$gO2!$1=%H3O2O:!ue$CQ!so$O3SHOeQHOeO?!ts$6QHLf0!s1$7QHKg054\!yH'!yM%2]QGvg0560!s>'!+0s~!+0sqCZQ!-+=2TO3SH!#D\$!#Ev~!#EvoSHQ!#xf2G\!#`z,!#`w~!#`wpIQDJ!$+H0!wV$!v0%!#w?~!#w?u!wG$eSHS!#`{&vO2SHT!#l]/g!#l]$!#Ml%1^Q2]!3w2$df0!#}r'!sf'xO2!#>0%2Q8PQ6?!s?'U!#CL02O2!xt$!sw'2O2SHU!'jt$G!%dE%013Lf0Q2f!t]0i!t]'!sa'!'kw'!+M3$!'t~%!ss'DPO2SHV!$T`$!s;+!+L]$HWQ>5QHUQHV!sA,!+LA%HUO!'tM@f2!:J-$!4^`$!+L;%!+J\,HW!#U|~!#U|~!#U|N!+IP,!3C7m!$/y$!'r`OGX!%f2+=8!#V5ZDc!3<%+BK!'rG+GYO2O2f3!#V>?<`f!$$x$fM!#V<~!#V<v!s2$!sh$3Qg057BQ!?K+$!%z7$!'rg%QGmQ2X!~N&HTO1SHXO3eO9Q@WQH8QHJQ@W!#B%+!:4n37j!:4n%SHY!#I1%!sR+>!sR6?!sR%ZO5SH[!sU1B!sU6C!sU%\O5SH]!sU1E!sU6G!sU%^O5SH_!sU1K!sU6M!sU%`O5SHa!sU1O!sU6Q!sU%bO5SHc!sU1T!sU6V!sU%dO5SHe!sU1X!sU6Z!sU%fO5SHg!sU1\!sU6^!sU%hO5SHi!sU1`!sU6a!sU%jO5SHk!sU1c!sU6e!sU%lO5SHm!sU1g!sU6i!sU%nO5SHo!sR-l!sR6!3F&$HpO5SHqO2SHrO2SHsO2SHtO2SHuO2SHvO2SHwO2SHxO2SHyO2SHzO2SH{O2g058PSH|Q1xQG~!zQ&HYQ7zQH1g059dSH}p!#M$$UQ1vQ79Q2fQGvQHYp+036Q!:[$+5;PSH~Q!s%'g05;nSI0Q1!:dI%I0Q2\Q1vQHXO2SI!0X,$O2SI!sA$1bQ7!'{^$!sN%79!'k4$I!43l$!ty$<KSI4QI0QI1!sS$!s1$3!-c-%O!:\H%f7f6O;!$IN~!$IN~!$INL!-N#X!%~,$!w0$3SI5!$IVW!-N%079O2SI6!$IV6Q!#HS~!#HSv!$Ot~!$Ot~!$OtyI5!&'h$I7!$OteI6!+tX>Q!#J>~!#J>z2\Q7:!#4U%8!#JI$!$5A~!$5A~+06P!$0^~!$0^vSI9!$04+!$4y~!$4y~!wA~!wA~Q!$4n+H1O2SI:!$4n%H0O2SI;O6SI<!$:%/!24,$I8!$+,$I=Q1^QGhQ7:O2!#X1~!#X1v!#Ov^!3n9VD_!#OTM!#7`$<F!'X#$:NQD^!#O_'SI!&JIC!'Oi\!t6+Q=8O7SI?!#RWB!sz@!#9i$!uC+DiO3SI@!uxNI@QDqO3SIAQ:NQ!#@x+!4SCaE\!#YF$^QE0QE[!#F?$!3X#%Q<VQ=t!#Re$SIC!2Jc+2\!50]$2TO2SID!#Ai%E!#;V$!,P}$JO2SI!@8U%2\QIF!+G?$IGQIEO!$&u-!#Sc:4!8h?/3Wp+064O5SI!~d%!#3`$!4SI~!4SI[3G!s+$!tv%KQ:dQ!~|%Dw!~|&eQI:QI;O6O=Q@WQH[QH{Q!#Kz+>Q2fQHZ!#Kz$Q!#Ku1=!#Ku&Zp+032!#Ku'!#Km'Q!#KE+=!#KE-=!#=n%I!#KE%Q!#K@+=!#K@%I!#K@~!#K@~!#K@~!#K@B=!#K@$J!#K@f=O2SIK!#K@~!#K@~!#K@~!#K@~!#K@~!#K@'J!#K@%L!#K@fK!#K@~!#K@~!#K@?>!#4P%M!#K@%I9Q!#BR8M!#BR%N!#BR&>!#BR~!#BR~!#BRX!#A+D!#@;b!zd$!#@,I!#?w%J!#?wcIBQ!#?K1ID!#5j%O!{W%!#?7&IGQIO!#?+DQ!#>j~!#>j{N!#>j&>!#>j6]QHz!#>j,BQ2fQH\!#>j8A!#>j&\!?Gn$!#>j>A!#>j-A!}@&P!#>j4A!#>j%P!#>j~!#>j~!#>j~!#>jBA!#>j$Q!#>jfAO2SIR!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'Q!#>j%S!#>jfR!#>j~!#>j~!#>j?B!#4P%T!#>jBT!#>j%U!#>j&B!#>j~!#>j~!#>j~!#>j^S!#>jTQ!#>jyAO2SIV!#>j4V!#>j~!#>j~!#>jBU!#>j&B!#>j6_QHy!#>j,EQ2fQH^!#>j8D!#>j&^p+02j!#>j?D!#>j-D!}@&W!#>j4D!#>j%W!#>j~!#>j~!#>j~!#>jBD!#>j$X!#>jfDO2SIY!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'!'Ic%IZ!#>jfY!#>j~!#>j~!#>j?E!#4P%[!#>jB[!#>j%\!#>j&E!#>j~!#>j~!#>j~!#>j^Z!#>jTX!#>jyDO2SI]!#>j4]!#>j~!#>j~!#>jB\!#>j&E!#>j6aQHx!#>j,KQ2fQH`!#>j8J!#>j&`p+02f!#>j?J!#>j-J!}@&^!#>j4J!#>j%^!#>j~!#>j~!#>j~!#>jBJ!#>j$_!#>jfJO2SI`!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'_!#>j%a!#>jf`!#>j~!#>j~!#>j?K!#4P%b!#>jB!7LA%Ic!#>j&K!#>j~!#>j~!#>j~!#>j^a!#>jT_!#>jyJO2SId!#>j4d!#>j~!#>j~!#>jBc!#>j&K!#>j6cQHw!#>j,OQ2fQHb!#>j8N!#>j&bp+02b!#>j?N!#>j-N!}@&e!#>j4N!#>j%e!#>j~!#>j~!#>j~!#>jBN!#>j$f!#>jfNO2SIg!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'f!#>j%h!#>jfg!#>j~!#>j~!#>j?O!#4P%i!#>jBi!#>j%j!#>j&O!#>j~!#>j~!#>j~!#>j^h!#>jTf!#>jyNO2SIk!#>j4k!#>j~!#>j~!#>jBj!#>j&O!#>j6eQHv!#>j,TQ2fQHd!#>j8S!#>j&dp+02^!#>j?S!#>j-S!}@&l!#>j4S!#>j%l!#>j~!#>j~!#>j~!#>jB!+O&$Im!#>jfSO2SIn!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'm!#>j%o!#>jfn!#>j~!#>j~!#>j?T!#4P%p!#>jBp!#>j%q!#>j&T!#>j~!#>j~!#>j~!#>j^o!#>jTm!#>jySO2SIr!#>j4r!#>j~!#>j~!#>jBq!#>j&T!#>j6gQHu!#>j,XQ2fQHf!#>j8W!#>j&fp+02Z!#>j?W!#>j-W!}@&s!#>j4W!#>j%s!#>j~!#>j~!#>j~!#>jBW!#>j$t!#>jfWO2SIu!#>j~!#>j~!#>j~!#>j~!#>j~!#>j't!#>j%v!#>jfu!#>j~!#>j~!#>j?X!#4P%w!#>jBw!#>j%x!#>j&X!#>j~!#>j~!#>j~!#>j^v!#>jTt!#>jyWO2SIy!#>j4y!#>j~!#>j~!#>jBx!#>j&X!#>j6iQHt!#>j,\Q2fQHh!#>j8[!#>j&hp+02V!#>j?[!#>j-[!}@&z!#>j4[!#>j%z!#>j~!#>j~!#>j~!#>jB[!#>j${!#>jf[O2SI|!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'{!#>j%}!#>jf|!#>j~!#>j~!#>j?\!#4P%~!#>jB~!#>j$J0!#>j&\!#>j~!#>j~!#>j~!#>j^}!#>jT{!#>jy[O2SJ1!#>j3J1!#>j~!#>j~!#>jA!{<%Dw!{<&!#>j2kQHs!#>j,`Q2fQHj!#>j8_!#>j&jp+02R!#>j?_!#>j-_!}@%J2!#>j4_!sL%J2!#>j~!#>j~!#>j~!#>jB_O2O3SJ3!#>jf_O2SJ4!#>j~!#>j~!#>j~!#>j~!#>j~!#>j&J3!#>j$J5!#>jeJ4!#>j~!#>j~!#>j?`!#4P%6!#>jAJ6!#>j%7!#>j&`!#>j~!#>j~!#>j~!#>j]!zd%!#>jOJ3!#>jy_O2SJ8!#>j48!#>j~!#>j~!#>jB7!#>j&`!#>j6mQHr!#>j,cQ2fQHl!#>j8b!#>j&lp+02N!#>j?b!#>j-b!}@&9!#>j4b!#>j%9!#>j~!#>j~!#>j~!#>jBb!#>j$:!#>jfbO2SJ;!#>j~!#>j~!#>j~!#>j~!#>j~!#>j':!#>j%<!#>jf;!#>j~!#>j~!#>j?c!#4P%=!#>jB=!#>j%>!#>j&c!#>j~!#>j~!#>j~!#>j^<!#>jT:!#>jybO2SJ?!#>j4?!#>j~!#>j~!#>jB>!#>j&c!#>j6oQHq!#>j,gQ2fQHn!#>j8f!#>j&np+02J!#>j?f!#>j-f!}@&@!#>j4f!#>j%@!#>j~!#>j~!#>j~!#>jBf!#>j$A!#>jffO2SJB!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'A!#>j%C!#>jfB!#>j~!#>j~!#>j?g!#4P%D!#>jBD!#>j%E!#>j&g!#>j~!#>j~!#>j~!#>j^C!#>jTA!#>jyfO2SJF!#>j4F!#>j~!#>j~!#>jBE!#>j&g!#>j2!#>a+lQ2fQHp!#>a8k!#>a&pp+02I!#>a?k!#>a-k!}7&G!#>a4k!#>a%G!#>a~!#>a~!#>a~!#>aBk!#>a$H!#>afkO2SJI!#>a~!#>a~!#>a~!#>a~!#>a~!#>a'H!#>a%J!#>afI!#>a~!#>a~!#>a?l!#4P%K!#>aBK!#>a%L!#>a&l!#>a~!#>a~!#>a~!#>a^J!#>aTH!#>aykO2SJM!#>a4M!#>a~!#>a~!#>aBL!#>a&l!#>a1O4!s$9QH8eQ@WQH9QHI!&h{/!AO}:!sB$u!A=['SJN!sA1!5T2%O5SJO!s@1!@rk'SJP!s@0!@b@+SJQ!s@1!@RK'SJR!s@1!@C4'SJS!s@1!@4S'SJT!s@1!?~P'SJU!s@1!?q''SJV!s@1!?d<'SJW!s@1!?X''SJX!s@1!7R'%O5SJY!s@1!?AS'SJZ!s@1!?74'SJ!&lI0!?,K+SJ\!s@1!>|@'SJ!&lN0!>sk+SJ^!s@1!>kt'SJ!&lS0!>d[+SJ`!s@1!>]x'SJ!&lX0!>Ws+SJb!s=-!>Wt'SJcO2SJdO2SJeO2SJfO2SJgO2SJhO2SJiO2SJjO2SJ!}b$lO2SJmO2SJnO2SJoO2SJpO2SJqO2SJrO2SJsO2SJtO2SJuO2SJvO2SJwO2!#G&+!zw0!#G/74qQ2fQGv!'5&'+04T!#G4>4q!#G4,4q!#9b%x!#G434q!#G4%x!#G4~!#G4~!#G4~!#G4A!w'$3SJy!#G4e4!yF$z!#G4~!#G4~!#G4~!#G4~!#G4~!#G4'y!#G4%{!#G4fz!#G4~!#G4~!#G4>4r!#4P%|!#G4B|!#G4%}!#G4%4r!#G4~!#G4~!#G4~!#G4^{!#G4Ty!#G4x!#5j$~!#G44~!#G4~!#G4~!#G4B}!#G4%!{<%!#v[1JNQJ!%U;,!#FQ'!#>p8t!#>p&1Sp+04P!#>l?t!#>l-t!}B%K0!#>l4t!sL%K0!#>l~!#>l~!#>l~!#>lBtO2O3SK1!#>lftO2SK2!#>l~!#>l~!#>l~!#>l~!#>l~!#>l&K1!#>l$K3!#>leK2!#>l~!#>l~!#>l?u!#4P%4!#>lAK4!#>l$K5!#>l&u!#>l~!#>l~!#>l~!#>l]!zd%!#>lO!#5W+!#>lqtO2SK6!#>l3K6!#>l~!#>l~!#>lA!{<%Dw!{<&!#>l2OQJ!%U=,!630'!#>k7w!#>k$!65F%L!#>j?w!#>j-w!}@&7!#>j4w!#>j%7!#>j~!#>j~!#>j~!#>j2!-?<'!#>T_wO2SK8!#>T~!#>T~!#>T~!#>T~!#>T~nQF!2ecfK8!#>F~!#>F~!#>F?x!#4+%9!#>FB9!#>F%:!#>F&x!#>F~!#>F~!#>F~!#>F]!zd%!#>FO!#5I+!#>FqwO2SK;!#>F4;!#>F~!#>F~!#>FB:!#>F&x!#>F6PQJ!%Tq,!#u&&!#>F84!#>F%53p+04H!#>F?4!#>F-4!}@&<!#>F44!#>F%<!#V2~!#V2~!#V2~!#V2;<HO3SK=!#>Tf4O2SK>!#V&~!#V&~!#V&~!#V&~!#V&~!#V&'=!#V&%?!#>bf>!#>b~!#>b~!#>b?~!#4H%@!#>bB@!#>b%A!#>b&~!#V&~!#V&~!#V&~!#V&^?!#V&T=!#>by4O2SKB!#>b4B!#>b~!#>b~!#>bBA!#>b&~!#>b6QQJ!%Ti,!$4L&!#>b75!#>b'7p+04D!#>b>5!#>b-5!#>b&C!#>b35!#>b&C!#mn~!#mn~!#mn~!#mnA!w'$3SKD!#>je5!{~$E!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'D!#>j%F!#>jfE!#>j~!#>j~!#>j>55!#4P%G!#>jBG!#>j%H!#>j%55!#>j~!#>j~!#>j~!#>j^F!#>jTD!#>jx!#5j$I!#>j4I!#>j~!#>j~!#>jBH!#>j%!{<%!#>j2RQJ!%Ti,!$Kv&!#>j88!#>j&:p+04@!#>j?8!#>j-8!}@&J!#>j48!#>j%J!#>j~!#>j~!#>j~!#>jB8!#>j$K!#>jf8O2SKL!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'K!#>j%M!#>jfL!#>j~!#>j~!#>j?!+<j%KN!#>jBN!#>j%O!#>j&9!#>j~!#>j~!#>j~!#>j^M!#>jTK!#>jy8O2SKP!#>j4P!#>j~!#>j~!#>jBO!#>j&9!#>j6SQJ!%Ti,!$cH&!#>j8;!#>j&?p+04<!#>j?;!#>j-;!}@&Q!#>j4;!#>j%Q!#>j~!#>j~!#>j~!#>jB;!#>j$R!#>jf;O2SKS!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'!01X%KT!#>jfS!#>j~!#>j~!#>j?<!#4P%U!#>jBU!#>j%V!#>j&<!#>j~!#>j~!#>j~!#>j^T!#>jTR!#>jy;O2SKW!#>j4W!#>j~!#>j~!#>jBV!#>j&<!#>j6TQJ!%Ti,!$zr&!#>j8!'ze&5Cp+048!#>j?!'ze-5!'ze%KX!#>j4!'ze%KX!#>j~!#>j~!#>j~!#>jB!'ze$KY!#>jfAO2SKZ!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'Y!#>j%[!#>jfZ!#>j~!#>j~!#>j?!'ze%K\!#>jB\!#>j%]!#>j&!'ze~!'ze~!'ze~!'ze^!zd%!#>jPY!#>jyAO2SK^!#>j4^!#>j~!#>j~!#>jB]!#>j&!'ze6JUQJp!#>j,!8fo&!#>j7!'ze&!8x\$4!#>j?!'ze-5!'ze%K_!#>j4!'ze%K_!$]2~!$]2~!$]2~!$]23!'zOf5DO2SK!'bc~!'bc~!'bc~!'bc~!'bc~1nQ!0D~$!#>Fb!'bU~!'bU~!'bU?5!'zA%Ka!#>FBa!#>F%b!#>F&!'zA~!'zA~!'zA~!'zA^!zd%!$]2P!'zAy!#5\$c!#>F4c!#>F~!#>F~!#>FBb!#>F&!'zA6JVQJo!#>F,!%QJ%!#>F72v!#>F%2sp+040!#>F>2v!#>F,2v!}@&d!#>F32!,6r%Kd!#V2~!#V2~!#V2~!#V2A!w'$3SKe!#>\e2vO2SKf!#V2~!#V2~!#V2~!#V2~!#V2~!#V2'e!#V2%g!#>jff!#>j~!#>j~!#>j?G!#4P%h!#>jBh!#>j%i!#>j&G!#V2~!#V2~!#V2~!#V2^g!#V2Te!#>jx!#5j$j!#>j4j!#>j~!#>j~!#>jBi!#>j&G!#>j6WQJn!#>j,!%ht%!#V28H!#>j%1_p+03l!#V2?H!#V2-H!}@&k!#V24H!#>j%k!#>j~!#>j~!#>j~!#>j;!#8J$l!#V@fHO2SKm!#>b~!#>b~!#>b~!#>b~!#>b~!#>b'l!y>&n!#>bfm!#>b~!#>b~!#>b?I!#4H%o!#>bBo!#>b%p!#>b&I!#>b~!#>b~!#>b~!#>b^n!#>bTl!#VNyHO2SKq!#>b4q!#>b~!#>b~!#>bBp!#>b&I!#>b6XQJm!#>b,!&$>%!#>b8!+Qi&5Q!8XI$!#>b>!+Qi-5!+Qi%Kr!#>b4!+Qi%Kr!#>b~!#>b~!#>b~!#>b;DiO3SKs!#>bfJO2SKt!#>b~!#>b~!#>b~!#>b~!#>b~!#>b's!#>b%u!#>bft!#>b~!#>b~!#>b?!+Qa%Kv!#>bBv!#>b%w!#>b&!+Qa~!+Qa~!+Qa~!+Qa^!zd%!#>bPs!#>byJO2SKx!#>b4x!#>b~!#>b~!#>bBw!#>b&!+Qa6JYQJl!#>b,!:je&!#>b7!+9u&!:k&$d!#>b?!+9u-5!+9u%Ky!#>b4!+9u%Ky!$,R~!$,R~!$,R~!$,R3!$\lgSO2SK!&:z~!&:z~!&:z~!&:z~!&:z~1nQF!,@YfK!&:l~!&:l~!&:l?5!+9Q%K{!#>FB{!#>F%|!#>F&T!#>F~!#>F~!#>F~!#>F]F!,@YTF!$\^zSO2SK}!#>F4}!#>F~!#>F~!#>FB|!#>F&T!#>F6ZQJk!#>F,!&Vf%!#>F73e!#>F&Zp+03`!#>F>3e!#>F,3e!}@&~!#>F33e!#>F%~!$,R~!$,R~!$,R~!$,RA!w'$3SL0!#>\e3eO2SL1!#V2~!#V2~!#V2~!#V2~!#V2~!#V2&L0!#V2$L2!#>jeL1!#>j~!#>j~!#>j?!+F{%L3!#>jAL3!#>j$L4!#>j&W!#>j~!#>j~!#>j~!#>j]!zd%!#>jO!#5W+!#>jp!#5j$5!#>j3L5!#>j~!#>j~!#>jA!{<%Dw!{<&!#>j2[QJj!#>j,!&n8%!#V28^!#>j&bp+03\!#V2?^!#V2-^!}@&6!#V24^!sL%L6!$tJ~!$tJ~!$tJ~!$tJB^!#>j$7!#VHf^O2SL8!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'7!#>j%9!#>jf!&;6~!&;6~!&;6?5!+/7%L:!#>jB:!#>j%;!#>j&_!#>j~!#>j~!#>j~!#>j^9!#>jT7!#VVy^O2SL<!#>j4<!#>j~!#>j~!#>jB;!#>j&_!#>j6\QJi!#>j,!',b%!#>j8c!#>j&fp+03X!#>j?c!#>j-!'l;%L=!#>j4c!#>j%=!#>j~!#>j~!#>j~!#>jBc!#>j$>!#>jfcO2SL?!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'>!#>j%@!#>jf?!#>j~!#>j~!#>j?d!#4P%A!#>jBA!#>j%B!#>j&d!#>j~!#>j~!#>j~!#>j^@!#>jT>!#>jycO2SLC!#>j4C!#>j~!#>j~!#>jBB!#>j&d!#>j6]QJh!#>j,!'E4%!#>j8g!#>j&ip+03!'At?5g!#>j-!'l;%LD!#>j4g!#>j%D!#>j~!#>j~!#>j~!#>jBg!#>j$E!#>jfgO2SLF!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'E!#>j%G!#>jfF!#>j~!#>j~!#>j?h!#4P%H!#>jBH!#>j%I!#>j&h!#>j~!#>j~!#>j~!#>j^G!#>jTE!#>jygO2SLJ!#>j4J!#>j~!#>j~!#>jBI!#>j&h!#>j6^QJg!#>j,!'\^%!#>j8j!#>j&mp+03!'Ar?5j!#>j-j!}@&K!#>j4j!#>j%K!#>j~!#>j~!#>j~!#>jBj!#>j$L!#>jfjO2SLM!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'L!#>j%N!#>jfM!#>j~!#>j~!#>j?!+/@%LO!#>jBO!#>j%P!#>j&k!#>j~!#>j~!#>j~!#>j^N!#>jTL!#>jyjO2SLQ!#>j4Q!#>j~!#>j~!#>jBP!#>j&k!#>j6_QJf!#>j,!'t0%!#>j8o!#>j&qp+03!'Ar?5o!#>j-o!}@&R!#>j4o!#>j%R!#>j~!#>j~!#>j~!#>jBo!#>j$S!#>jfoO2SLT!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'S!#>j%U!#>jfT!#>j~!#>j~!#>j?p!#4P%V!#>jBV!#>j%W!#>j&p!#>j~!#>j~!#>j~!#>j^U!#>jTS!#>jyoO2SLX!#>j4X!#>j~!#>j~!#>jBW!#>j&p!#>j6`QJe!#>j,!+3Z%!#>j8r!#>j&tp+03!'B>?5r!#>j-!'{f%LY!#>j4r!#>j%Y!#>j~!#>j~!#>j~!#>jBr!#>j$Z!#>jfrO2SL[!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'Z!#>j%\!#>jf[!#>j~!#>j~!#>j?s!#4P%]!#>jB]!#>j%^!#>j&s!#>j~!#>j~!#>j~!#>j^\!#>jTZ!#>jyrO2SL_!#>j4_!#>j~!#>j~!#>jB^!#>j&s!#>j6aQJd!#>j,!+K+%!#>j7!?9G$GvQ5vp+03!'BF?!7<G%!#>j$4|!}@&`!#>j34|!#>j%`!#>j~!#>j~!#>j~!#>j;:ZO3SLa!#>be4|O2SLb!#>b~!#>b~!#>b~!#>b~!#>b~!#>b'a!#>b%!'qffLb!#>b~!#>b~!#>b?!+1-%Ld!#>bBd!#>b%e!#>b&!+1-~!+1-~!+1-~!+1-^L!'qfT!#5W+!#>bp!#5j$f!#>b4f!#>b~!#>b~!#>bBe!#>b&!+1-7bQJc!#>b,!+bN%!#VN8!+1-&5yp+03!'B>@!+1--5!+1-%Lg!#VN4!+1-%Lg!#VN~!#VN~!#VN~!#VNB!3IZ$Lh!#VNfwO2SLi!#>j~!#>j~!#>j~!#>j~!#>j~!#>j'h!#>j%j!#>jfi!#>j~!#>j~!#>j?!+1R%Lk!#>jBk!#>j%l!#>j&!+1R~!+1R~!+1R~!+1R^!zd%!#>jPh!#VNywO2SLm!#>j4m!#>j~!#>j~!#>jBl!#>j&!+1R3!#>a+!+yr%!#>a8z!#>a&|p+03?!#>a?z!#>a-z!}7&n!#>a4z!#>a%n!#>a~!#>a~!#>a~!#>a2D!$]7`D!$]+~!$]+~!$]+~!$]+~!$]+~!$]+'D!$]+&!-v_fD!$]+~!$]+~!$]+@{!#4/%!-v_BL!-v_%L!-v_&5{!#>@~!#>@~!#>@~!#>@^!-v_TD!$]+z!xX$!-v_4L!-v_~!-v_~!-v_BL!-v_&!{<%!#>@,!,@0:!s$7QH9!,@D$:QHHQ!1&A/!BW11!s:$!BW/'!#?L+!<BD+!#?L62!#?L%7pp+02E!#?L?2!#?L-2!~C&!-wb45!sL&L!-wb~!-wb~!-wb~!-wb3!47y'!#Vq_2O2SL!&<,~!&<,~!&<,~!&<,~!&<,~1nQ!4=N$!#Vcb!&;w~!&;w~!&;w?7!$SI&u!#?IBu!#?I%v!#?I%7o!#?I~!#?I~!#?I~!#?I]!zd%!%|WP]!#?Iy2O2SLw!#?I4w!#?I~!#?I~!#?IBv!#?I%!{<%!#Vc7!#>Q&!#>=86!#>=&tp+02!+IJ@6!#>=-6!}7&!,P$456!#>=%!,P$~!,P$~!,P$~!,P$3Cc!#>=_Cd!#Vc~!#Vc~!#Vc~!#Vc~!#Vc~!#Vc&Cc!#Vc%y!#>@eCd!#>@~!#>@~!#>@?!,]1%Lz!#>@Bz!#>@%{!#>@&q!#Vc~!#Vc~!#Vc~!#Vc^y!#>@S!#5L+!#>@q6O2SL|!#>@4|!#>@~!#>@~!#>@B{!#>@&q!#Vc3QH:!#V9$;QHG!#>O+!1tT1!#>V$g05<!Hd/%7h!sI$!sL2D[QHQQHSO9!s-%!|~<DP!|~&!,Y_&2]!|~~!|~~!|~~!|~a!2fL$!|~Q!'LEy1vO2SL!,Y_4L!,Y_~!,Y_~!,Y_BL!,Y_&!{<%!$7i1!1~#%HFQ!7'_$!1}/,7CO2SM0Q8BO3SM1!sD3GO2SM!Bb\$SM3!sD3MO2SM4!;m0$M5!sD3QO2SM6!;m,$M7!sD3ZO2SM8!;m&$M9!sD3eO2SM:!;m#$M;!sD3iO2SM<!;l|$M=!sD3nO2SM>!;ly$M!3JJ,H!;ls$M@!;ls$MAO2SMBO2SM!uz$DO2SMEO2SMFO2SM!up$HO2!t+3aO2SMI!;lS$MJ!sD3^O2SMK!;lP$ML!sD3?O2SMM!;lM$MN!sD3VO2SMO!;lJ$MP!sD3~O2SMQ!;k~$MR!sD3yO2SMS!;le$MT!sA/2wO2SMUQ1TQC}O1SMVO3SMWO2SMXO2SMYO2SM!wS$[O2SM\!9-~$M1QMHQ!31U$!1c@$k!C%1%=!t'%f!yI%pB0145p+025QM0f@Q7CQ6AQ2oQ2pQ7CQ2{!#N$$O6!s|$3QMG!s|3G!s|2C!s|/1QM2f@Q7G!s|-G!s|35QMF!s|3M!s|2D!s|-1mQM4f@Q7M!s|-M!s|37QME!s|3Q!s|2E!s|/iQM6f@Q7Q!s|-Q!s|39QMD!s|3Z!s|2F!s|/eQM8f@Q7Z!s|-Z!s|3;QMC!s|3e!s|2G!s|/aQM:f@Q7e!s|-e!s|3=QMB!s|3i!s|2H!s|/]QM<f@Q7i!s|-i!s|3?QMA!s|3n!s|2I!s|/YQM>f@Q7n!s|-n!s|/!ss18J!ss2K!ss/XQM@f@Q8J!ss,8J!ss-!#oN3@WQMJQM\!u%3a!t42:!t4/LQMIf@Q7a!u%-a!v#3LQM[!s|3^!s|2<!s|/HQMKf@Q7^!s|-^!s|3NQMZ!s|3?!s|2>!s|/DQMMf@Q7?!s|-?!s|3PQMY!s|3V!s|2A!s|/CQMOf@Q7V!s|-V!s|3RQMX!s|3~!s|2!2d6%45f}QMQf@Q7~!sy-~!sy3TQMW!sy3y!sy17|!sy+~QMSf@Q7y!sy-y!sy-g05>DSM]Q1=Q!#6B$!3FI'k!3FIVg!3FIpg!3FI1g!3FI1g!3FI1g!3FI1g!3FIVM^g05>bSM_QFxQ2w!vH$1QMVfDQ2wO!<O@$=QMVO2SM`O6!wW,MV!wM/MV!wM'QM`Q!2E#$wO2f0O6i461ApB214!}F2!#@X%!#J]$<QHEQ!<-l,fHQ2rO2SMaQ1T!w7,O1SMbO3SMc!#;{12tO2SMdQ1T!wT+O1SMeO3SMf!sR3zO2SMg!t#$eQ1!Hz}r!s%55!BH+$!s$`!uM,2O1SMhO3SMi!uL/@}O2SMjQ!<&b'!AVi%SMkO2SMlO2Q!{b&!;yT&M^Q!xf&r!xf'bfDQ2r!xf,b!}B$Mc!}<'!wQ'!2J;$Mm!xr/!sC+!G0o%!x~&!sp&mO2!y-&r!y-%!y%%!~F$fQMl!tk'd!tk4t!tk'efDQ2t!tk,eO2SMnO6QMf!zS'e!zS0e!zS,n!tK&t!tK4iQMk!tK'g!tK4z!tK&1TQ5!J;A,!3IX+1SMofDQ2z!tf,o!vS$!wa%MgQMo!3M3'Mo!tn0h!tn'g05?!Ih>+O1!t{&z!t{0!#5_0@}!#5_0!xe+h!wD/p+07^QMjf@Q@}!#5n+@}!#;l3QH<!}@%?QHD!v-&H=!v-4i!v-+g05ASSMpQ1vQH>!v$%qfDQ2i!v$,q!v$-H!s6$3!y`,!sa%G{O2SMrO1!uC/Gt!v8-BaQ1n!sZ&1TQMrQG{!t/$nQ1=!#O_$Q1TO2!t$$nQG{!s@$LQ1nf0QGs!sp%2!#Um~!#UmoQ!#fz@!#fXE!;%&&MsQ;~QM!'2X&!#T?@!vS+!7+[$!2O++MtQM!wU$112!>wG'8EO1!2oh~!2ohwMrg05C>!z4%!x}~!x}q!xz3!6]hPzQ!=^D-!xq;Q!9O{$1v!@%C~!@%Cj!#r4C!@%F%eQ1v!{-/u!@%N-M!9kR%1!@%N&MuO2SMv!#\?0!9Rq/Mu!@%N?!sb0127!#3d~!#3d{!#b'9!?,0D!zD?g05DRQ1nQ>I!:=1$!#4A,!z{?MsQ!>/]-!#tJD!t2$!#Z%$^g05E5Q1kO!2ur$!xw/w!xi%Mw!M|U%!#as-!#57'GO1p+08<O!t<%!{v~!{vki47!?,R&!#>q$7i48!s8'7!s8$!vR%KO4O6O8QGz!#AA0HBQHC!#>9&@!#>93l!#>9%HAfDQ2l!#=|'HAO2O6QH!#V]&G}!#=a/u!#D81G}O2QG|!tI-2nQ2}fBf1g05ERf1Q2{Q2{Q71f0O5O2i492Hr!sj$9!xV$0!#U-2!s$1i4:4HAF!5@D$:i4;4HAF1!s4$;!s:'<4HDI!sH%<i4=4HDI!sH%=!s:'>3HB!s9%>i4?3HB!sT%?i4@3Hms!s3$!#fb$9i4A4__rc!s:$A!tw$@i4B4Hinv!s4$B!7wS$n211100001012!s/$!#3O$39i4C3Hf!uZ%C!sSED2HR!sR$D!sRC!vN$3!sL'0!sL-124000i4E1e!u-$Ei4F5Hacc!uQ%Fi4G4Hac!uK%Gi4H4Hsok!s4$Hi4I3Hfb!s3$Ii4J3Hv!s3%Ji4K5Hpin!sk%Ki4L4Hsc!vf%Li4M4Hsc!vg%Mi4N3C8!zP$4Ni4O4C!5E@&Oi4P4C16!s4%Pi4Q4C1!7/G$4Qi4R4C!5D8%4!|+$4N!s\'S4C!~v&4Si4T4C144!s4$Ti4U3C9!z/%Ui4V4C1!#3M$4Vi4W3Wh!u#%Wi4X3AM7!v{$Xi4Y3AM6!s3$Y!vb+0!w\;Z3AM5!sS$Z!sSE[3AM4!sS$[!sSE\3AM!|S%\!x97!sS1]3AM2!sS$]!sSE^3AM!4hk$^!sSE_3AM!s3$4_!z6?!{y%`3Q1!tU%`i4a3Q1!v9%a!{DEb3Q2!tb%bi4c2Q8!s2$c!s_Ed3Q2!vE%d!sSEe3Q2!wG%e!sSEf3Q2!tU%f!sSEg2Q!yW%g!sREh2Q!vC%hi4i3Q2!s_%i!y%Ej3Q2!zX%j!t4Ek3Q2!wE%k!sSEl3Q2!tb%l!sSEm3Q2!y%%m!yVEn3Q19!sS$n!t$Eo3Q1!w9%o!t$Ep2Q!t#%p!sRC!sF_!{?%q4ZPV!#3B$qi4r4ZHD!s4%ri4s3ZPV!s3$si4t3ZHD!s3$ti4u2ZW!s2$ui4v4L19!w%%vi4w4L17!x9%w!v5?!tL%x4F21!sT%xi4y4F2!{+&y!vqEz4F23!tF%z!sTE{4F24!xJ%{!sTE|4F24!wv%|!sTE}4F25!u<%}!sTE~4F26!u\%~!sTD504F27!u\$50!sTE14F28!s4$51!sTE24F28!u\$52!sTE34F29!u\$53!sTE44F30!u\$54!sTE54F3!#6^$55!yLD563A01pB2156i573Wao!s3$7i584Wlbs!s4$8i593Ww!s3%9i5:3US8!s3$:i5;3L!x{%5;i5<3L!u|&<!txE=3L!u{&=!sSE>4L1!u{&>!sTE?4L20!tW%?!sTE@4L2!s4%5@!sTEA3L!z2%5A!sSEB3L!{c%5!#CqD5C4L1!#63$5!#CrD5D4L1!xW&!#CtCi5E4L13!w4%E!sTEF4L16!tX%F!sTEG2L!uZ%G!sR'!#77;5H3L!#4T$5H!sSEI4L14!w2%I!tUEJ4L16!tW%J!sTEK3L!#5w$5K!sSEL3L!#3@%L!sSEM3L!#4q$5M!sSEN4L1!#?$$5N!sTEO4L18!u+%O!sTEP4L15!u,%P!w3EQ3L!#5F%Q!sS?!#3>$R2G!t#%Ri5S2G1!s2$S!s^+0!s^8Ti5T3_H!s_%Ti5U3SST!s3$U!tmEV3SPB!sS$V!sSEW3_H!tb%W!sSEX3_H!uo%X!sSEY2_H!sR$Y!sREZ3SSS!sS$Z!sSE[3RTC!sS$[!wEC!4OSW2!HBA%2!HBAf2!HBA+2!HBAE2!HBA72!HBAH2!HBA<2!HBA%2!HBA?2!HBAH2!HBA>2!HBAeep!{^&\2A!~~%\!|??!y,%]2A5!sR$]!sRCp!{U1!sL?!{NDp!{HJ^2A!|u%!#P3D5_2A!|t%!#P2C!{FYH!{F&E!{FW!Kj^2D!{F,D!{F7!Kj^1F!{F8G!{FID!{F=D!{F&D!{F@D!{FID!{F?J!{Ffi5`3HHIpB215`i5a3Hfl!s3$ai5b3HKF!s3$bi5c3HIN!xz$ci5d4HOU!#8U$d!{vEe5Hstrm!sU$e!z3Ef3H!#9+%f!sSEg3HHD!sS$g!sSEh3HPV!sS$h!sSEi2HW!sR$i!sREj2H!#9'$j!sREk3Hsp!sS$kf!#9'Ai5l2H!#9W$li5m4HGR!vd%mi5n2MF!s2$n!tAEo3_H!#4l$!#T,D5p3_H!#4m$!#T-Ci5q3_H!#@j$q!sSC!y>Er3_H3!ss$r!sSC!sL$T!syEs2Zs!sR$s!sxH!#?`C!sL$!#71e2!sL'ri5t2MP!s2$t!w6Eu2M!z#%u!tRHT!sLH!ul~!ul1!u:%v3Hsc!sS$v!sS'!#9L:i5w4El!@eg$5wi5x3Eh!s3%x!xjEy3Ew!sS%y!sS=i5z3HS!z4%zi5{3HRZ!s3${!t/E|2H!#4V$!#Xs+0!u>;}3Hs!#?3$}i5~3Hsn!s3$~i603HshpB0160i613Hw!~A$61i623Hh!s3%2i633Hi!sM%3i643Hst!s3$4i653Hml!s3$5i663P1!}G$66i672P!~U$67i683P11!s3$8i693HRG!s3$9i6:4HSP2!s4$:i6;4HSPL!s4$;i6<4HFRM!s4$<i6=3HAF!s3$=i6>3HDI!s3$>i6?1T!s1$?pB013Ki6@2m!t<%@i6A5regs!vU$6Ai6B4reg!w_$6Bo").
Qed.

(*       , the both image: one turn's registers as pins: LKREGSL, LVREGSL's (t0 = hash_shift, var 38; t2 = W, var 39;
   t3 = its complement; a4 = sym_end, var 48) and t1 = s (35), a7 = ins_h (37) *)
#[local] Definition TPINSL : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160));
   (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat);
   (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 140)) 3); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
   (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88)) 3);
   (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 160)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ESub (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 18446744073709551615) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39%nat)); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 48%nat);
   (6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat)].

(*       , the both image (EVENTS-<11-15 pc>       /       ; 17 answers: the 17 first reads; head[h]'s shadow byte is read
   again behind the prev store and the executor knows it): strstart's shadow; window[s + 2]'s shadow; hash_mask's
   shadow; window[s + 2] (var 46); ins_h's shadow; hash_mask (var 40); &head's shadow; HD (var 41); head[h]'s shadow;
   &prev's shadow; head[h] (var 43); w_mask's shadow; PV (var 42); w_mask (var 44); prev[..]'s shadow; match_length's
   shadow; match_length (var 36) *)
#[local] Definition TRDSL : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40%nat);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat)].

#[local] Definition il_pcL (Y : deflate_state) : word :=
  if ds_match_length Y - 1 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x858)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x720)) : word).

(** * f + 0x720: one turn of the insert loop (DeflFast6u_M.istep_st) *)
Lemma il_blkL_h : forall regs m1 m Y se,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length Y - 1 <> 0 ->
  DI m1 m Y -> AF m -> SPLL m -> LKREGSL regs -> LVREGSL regs Y se ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h Y) ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_match_length Y <= 258 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 4 <= 2 * ws -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 2 < 2 ^ 31 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h Y < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask Y = hs - 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask Y = ws - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift Y < 32 ->
  0 <= se < 2 ^ 31 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window Y) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head Y) j < 65536) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0x720)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (il_pcL Y) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_M.istep_st Y) /\ AF M
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 320 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v)
    /\ LKREGSL R /\ LVREGSL R Y se
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h Y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window Y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart Y + 3)))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 6; 10; 11; 13; 17; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_11h2.il_blkL_h2 fx ROM mem S p zp ds flush ra sp RNG HA HF). Qed.

End Walk.
End FXG.
