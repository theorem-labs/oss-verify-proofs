(*           HELPER SPLIT (                              ,              's shape       ), proof only: lines 1-535 of the
   main text (source CompressBlk6a_4.fk.v, md5                                 ) byte for byte with #[local] Definition copies, then the main's dcode_siteA word
   for word (source lines 536-648) as <name>_h; the main proves each by its _h lemma with the same statement. *)
(* RETARGET     (                               ,                         ):    x1    x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b4 (seat of             ): compress_block on the both image, the distance's index, the distance code's send and the distance's extra bits, made by                           from the ASan text and the runs' files of                  What the both code changes (both-patched.dis l.134000-      ): the code points f + 0x740, f + 0x77c, f + 0x978, f + 0xb64; d1 x27, the index x10, the code x24, 4 * code x26, bi_valid x25, and the tables' addresses kept in x6 (with their complements in x10) across the cuts; the extra bits' send reads the frame cell SP + 32 (SPLA). The other comments are the ASan text's. *)
(* reloc14 640a78567b9df84a90770914fc2de3c7 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 4: the distance code and its extra bits. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib
  TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6a_4h () := KReplay.lz_vm "#$9SC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vE>Z01!s`>t!sB<3add!s}@2!sa=powC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A?CompressBlk6a_16KREGSA!vI82eq00C8!tJZ8PropExec4getrK!x]D!yr-!tR-4True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2z!w5~15EREGS!x[=div!wQ:x00I!uX[4LibA5ExecF7mstepsF00!u\n6Segs6a8s6a_segs!yJfmkst!tpu7s6a_romC>!t$l@!xP14h3FXG4Walk6dc_idx!#4t;4bool00!zv_9!zv%Tac6reg_in!zy~5CLOBIK!uDA!#4v=sub!ua_7BitsLib3BRH!sn_8DSLayout8dsl_SIZE!sth=p_pending_buf!}z9or!x\a6MemRel;sub_frangesC;!x^h7!u;%A:HIGHMEM_LO!y`n;TreesApiF6a:CB_FRAME6a!yA<8ltb_spec!|I<8BoolSpec!#=`=3ltb!zl,5Lists7ListDef6Forall02I!wU_!}3%8sidecond!xKb!st'c_denot!~ui3mkEC!vd;3app!~-=list02C:!#7qZZlibSpec6zmodel<DeflateState>ds_lit_bufsize!t3y;ds_sym_next!u]B1!#7'iNoVals!uE\!|I$3D6U!#6z/u_13cbF!wP}!#4g,!z4jF0'K!|ho1K!#LU?5Instr;branch_!sX$5K!#D=h4expr01!stp3!stp2!{B<3nat!sEC1!#=gA!w@U6C4!#78%9micromega9SatDivModCZ_mod_nonneg!s,&!#7i;6modulo!sF<>pow_pos!sn&I!#J_<!#8u<:pow!tV'!u/Bdiv!u/1I!sW5:ZM!s1';!t8%!xN$!#R'=!#40$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!~&%!t|D4K!t|L!su77EnvRing5PE!|0&!stB3Op205!spE!|<>!ur$!sF=!#WY&2!t3E3!t}I3!wm<8B!v;&C!z^@CZ!sT$Checker_sound!#T272eq01!srA=!sr0C!zl<4find!#TXjed!yaF5!sJF3!#DVB1!#C`e9scs!#Can=!tj%_of_rev!x#83a!|~$!#9dn:!u3i7pins_ok!#3R<prod!#XA]!u270K!t<A1C!xu:3nth!}nE7K!|1@!#8]/!#4AD5Psatz06!sOK2!tLN!#626!#9E+3!sD@!vC-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#=C;;le_preorder!yQ<:comparison!xa>!sL/!#7;E4!#4cjvv!|Pi8vb_goals!u~<3nat00!#JUk;LmatchModel8wb_range!t+yp!t+s8TreesTabAlength_code_bound!t2u?dist!t0~abAextra_lbits!t2|base_!vM&!u>~ra_d!u>~b?!u>$!wY$!t0%!}~i3vf!#V3i8f!~#&!sujrg!~v&!#@Ad6region!#]o]!#n8,6acc_in!u\_7!te%F7accs_ok!srg8run_accsC=!uZ[!#m&IcbCA!xRi;entry_state!#`l;6!}r%!vBg<symexF!#JA%!#G1fym!u4%!$#8>1Z03!{'gs!vL$!#Dz`!u/5!#fkf3run!$$Q=N00!#{>@;bv_unsigned!sPA5bv_eqC!#JC68eq_ind_r!uGf7reg!}Oc!w}+_reg!#5ki7changed!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#RNd!vF+_log!#WD9x!#K[-!{@2tra!woh6sr_ge!#Tii:!#}C$_sub!#LY;Bdiv_le_lower!#@I$!#KlD5!#ud<mul!t:Bt_upp!t:'C3!#3U$7tactics<f_equal_help!#]7H1".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1: carried word for word from the placed ASan twin (        ) by           *)
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the sites' stops: the loop head, END_BLOCK, the literal and match entries, after each bi_valid store, and the
   distance code's table index *)
#[local] Definition cbCA : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x174));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x51c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x740)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978))] [].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let HLb : BRH F S p PBL := CompressBlk6a_1.cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := CompressBlk6a_1.cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := CompressBlk6a_1.cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := CompressBlk6a_1.cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := CompressBlk6a_1.cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := CompressBlk6a_1.cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := CompressBlk6a_1.cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := CompressBlk6a_1.cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := CompressBlk6a_1.cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := CompressBlk6a_1.cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := CompressBlk6a_1.cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := CompressBlk6a_1.cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := CompressBlk6a_1.cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := CompressBlk6a_1.cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := CompressBlk6a_1.cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := CompressBlk6a_1.cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := CompressBlk6a_1.cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := CompressBlk6a_1.cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := CompressBlk6a_1.cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := CompressBlk6a_1.cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := CompressBlk6a_1.cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := CompressBlk6a_1.cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := CompressBlk6a_1.cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := CompressBlk6a_1.cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := CompressBlk6a_1.cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := CompressBlk6a_1.cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6a_1.GI S p PBL).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation SHM := (CompressBlk6a_1.SHM S p PBL LT DT).
Local Abbreviation SPLA := (CompressBlk6a_1.SPLA S sp).
Local Abbreviation cbF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : rng RNG (sp - 144) 144.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPB0 HPBL HRPs. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HRLTd : rng RNG (LT / 2 ^ 3 + 2147450880) ((LT + 1144 - 1) / 2 ^ 3 - LT / 2 ^ 3 + 1).
Proof using HLT HRLTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRLTs]. Qed.
Lemma HRDTd : rng RNG (DT / 2 ^ 3 + 2147450880) ((DT + 120 - 1) / 2 ^ 3 - DT / 2 ^ 3 + 1).
Proof using HDT HRDTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRDTs]. Qed.
Lemma HRTABd : rng RNG (addr! (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)) 425.
Proof using HRTAB. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
(* the static tables, _dist_code through base_dist's redzone *)
Lemma HATAB : amem_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392.
Proof using DT LT S. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.
(* symex folds a table's shadow address (A + 4 i) / 8 into (A / 4 + i) / 2: back to the division by 8 *)
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF].
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac keep_arith :=   (*           (    , proof only): one pass over the Props, same result; see the note below *)
  let rec go :=
    match goal with
    | H : ?T |- _ =>
        lazymatch type of T with Prop => idtac end;
        tryif is_arithZ T then (revert H; go; intro H) else (clear H; go)
    | _ => idtac
    end in
  go.
(*            the earlier body, `repeat match goal with H : ?T |- _ => (Prop) tryif is_arithZ T then fail else clear H end`,
   re-scanned every kept arithmetic hypothesis before each clear (Ltac profile of CompressBlk6a_5:        is_arithZ calls,
   18 s of end_blkA). This one visits each Prop once: an arithmetic one is reverted and comes back (`intro H`) after the
   rest is done; any other Prop is cleared. *)
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; rewrite ?div2_as_div8, ?div4_as_div8; lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div HRPd
      | context [LT] => acc_div HRLTd
      | context [DT] => acc_div HRDTd
      | context [S] => acc_div HRSd
      | _ => nf; acc_div HRTABd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [LT] => acc_by HRLT
      | context [DT] => acc_by HRDT
      | context [S] => acc_by HRS'
      | _ => nf; acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

(* a shadow byte of one object apart from a store into another (sh_sep's match cannot take one range twice) *)
Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia ].

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        match goal with H : getr rs r = zw _ |- _ =>
          rewrite H; first [ reflexivity | f_equal; nf; lia
                           | lazymatch goal with |- zw ?a = zw ?b =>
                               lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                 apply bv_eq; vm_compute; reflexivity end end end ] end
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; tab_range ]
    end ].

Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*                    (proof only): the symexF open-assert block below is copied WORD FOR WORD from the placed AU
   D17b/DUAU/Tr2/D6A/InitBlk6a.v (         , =            's ASan InitBlk6a ed.2 block); run_open / scm are this
   text's own run with symexF_open and the match run puts after symexF. *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   (*                     obF_acc up to its per-goal `try symexF_acc` *)
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex_dbg s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6a_rom)
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HRC HP HAG HAG0 :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  unfold cell in Csn, Csb, C40, C16, C5936, C5940;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cellsA _ _ trodA_ok6a HRC) as Tlc; pose proof (dist_code_cellsA _ _ trodA_ok6a HRC) as Tdc;
  pose proof (extra_lbits_cellsA _ _ trodA_ok6a HRC) as Txl; pose proof (base_length_cellsA _ _ trodA_ok6a HRC) as Tbl;
  pose proof (extra_dbits_cellsA _ _ trodA_ok6a HRC) as Txd; pose proof (base_dist_cellsA _ _ trodA_ok6a HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6a] in Tlc, Tdc, Txl, Tbl, Txd, Tbd;
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in let S3 := fresh "SH" in let S4 := fresh "SH" in
  let S5 := fresh "SH" in let S6 := fresh "SH" in let S7 := fresh "SH" in let S8 := fresh "SH" in
  let S9 := fresh "SH" in let S10 := fresh "SH" in let S11 := fresh "SH" in
  destruct SH as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).

Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' (apply would otherwise
   unfold szwrap trying to match 0 - bv + 16) *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

(* U's distance-code index (D6U/CompressBlk6u_3) *)
#[local] Definition dc_idx (d1 : Z) : Z := if d1 <? 256 then d1 else 256 + d1 / 2 ^ 7.

Lemma d_code_idx : forall d1, 0 <= d1 -> d_code d1 = arr_get dist_code_a (dc_idx d1).
Proof using .
  intros d1 Hd. clear -d1 Hd. unfold d_code, dc_idx. destruct (d1 <? 256); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma dc_idx_range : forall d1, 0 <= d1 < 32768 -> 0 <= dc_idx d1 < 512.
Proof using .
  intros d1 Hd. clear -d1 Hd. unfold dc_idx. destruct (Z.ltb_spec d1 256); [lia|].
  split; [apply Z.add_nonneg_nonneg; [lia | apply Z.div_pos; lia]|].
  assert (d1 / 2 ^ 7 < 256) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(* ---- the distance's table index, from +0x4c8 to +0x4dc: s9 = d1 = dist - 1, t1 = dc_idx d1 ---- *)
Lemma dd_blkA : forall regs m sx d1,
  0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (d1 + 1) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x740)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc_idx d1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HDT HLBr HLT HLb HPB0 HPBL HSP47 HSPH Hsn.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_4h ()) [] "#/Gjp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3nS1@Q1@g004LS1Ag004gS1Bg005CS1Cf1O2S1Dg005aS1Eg006=S1Ff1g006ZS1GQ11!tb+HO2g0078S1IQ1G!t|/JQ!sP&!s%+!s?&KO1S1LO1S1MO1S1NO2S1OO2O2Q1AQ1DQ1Ef1!sr'!s%;;!sq%PO1S1Q!uV%O1S1R!s,%SO1S1TO2S1U!tm%US1Vp,1Sp,2spp,2LTp,2DTf5f3O6g0097S1W!vY%9QS1Xf6g00:XS1YQ15!tZ'1!s+'!u>&ZO1S1[!s2%\g00;;S1]g00;WS1^!s^$\O2dO3!tQ$<:S1_Q1Ff3!su$3O1O2O1O3Q!wF$=DS1`!to1f7O4!v/$WQ1=Q1Xf7Q!t\0!tL$aO1S1bQ1]O3S1cO2Q1_!uO$!t$&!sc9!z1$d!s[&e!s[$Q1Fp,1S!w<@!x2%!sc$fO1S1gO1S1hO1S1i!uz%j!wN'O1S1kO2S1lO1S1m!tY>2Q!xw%nO1S1o!ta&p!ta$f5!u;@!{m$q!sX&r!u;&GQ!|$%sO1S1t!sd>!uB%!|^$u!t~%v!sq&w!v-:!sX%!uY0xO2S1yO1S1z!uYA!vM${O1S1|!t4&}!t4'g00>eS1~Q1lQ1IQ1JQ1HO2S20O2S2!{lD!wk;!s%>MO1S22!u=,!uG-23!s=7!sI14O2O1S25!ug>gO1S26!u_%27!u_'Q1~!vs8!u&+i!t1'8!t<,9O2S2:Q!v+%;Q!tL'<O3!xE<2Q1KO1S2=!sh%>!tV&?!tV0y!sy&@!sy+AO3O2!s$/g00?BS2BQ1>!s%$Ag00?\S2Cg00@jS2Dp,3RNGg00BES2Ep,2fxf9!tZ$<!w}7!wG+!s82!s/%{!w+1FO!wC8G!uC&Hf8g00CLS2IO5Q!tK'0!tK4!tB7!t&;J!t&&Kf8Q2IO5!#4'%!#6470f7O6!xn00!wK1[O1O1!sw&LO2S2MQ1_f6!~/40!|614O1S2N!s`+OO2S2PQ1_g00DfS2Q!sh$!sj?ZO1S2R!se&S!~s,!wR5!z;2!vE+uO1S2T!vA7!vE%U!s,%VO1S2WO3S2XQ16Q15O1S2YQ1Wg00FRS2Zg00G2S2[f0g00H?S2\!yi$I`S2!tk$^!u7,2f1O2S2_Q1Xf;f1O2O3!#=A$i201rpB1120!zV,i211RpB0121O2f1Q!#9,39!#9,1:!v>-fO1S2`!v>&a!#8}&L!#8}4!s[/LO1S2!#9Z%2!#9Z$Q2:O1S2d!s\;N!sT&!#9S<!~D/fO2S2gO1S2h!tU>[O1S2i!t#&j!t#1s!}{%k!se;s!s]&l!t^92N!tY'mO2S2nO1S2o!tY>1!#9u$2pO1S2!#9z%2!#9z%2!{'$s!#4P-!sa+!|r't!sQ$g00J@S2u!x&$!v;1!z?+S2vO2S2wO1S2x!#4Q-!tj0;Q!#>:?;Q!#=|$m!s>5!#<Y%9!sZ7!uG$t!s>5wO2Q!#;83;Q1}O2Q!#8g3;Q27O2Q!#7Y0;Q2?O2Q!#6s4Q!#6n,Q2CQ!#6d&!#5:'=Q2Hf<Q!#5N12K!s:&!#4c@;!#4c-!#4A$:!uo12P!x1$Q!s>$!s@&2XQ2YQ!}g+!}^%?!}^/!}Y3!}T'!sD%f0!uo,<Q!}+@=Q!|n$!|f4=Q!|X$!|,4=Q!{o$!{^4=Q!{P$!{&4=Q!zd$!z\1=Q!zN$!yu>>!te:>!te:>!te:>!te:>!te7>!te5!s[0?!{ZA?!{Z:?!{Z+=!sZ7!{Z8?!{Z:?!{Z:?!{Z7?!{Z\AQ2Hf@!{Z6@!{ZF?!{Z5>!{Z:>!{ZBC!{ZY@!yT$S2y!yW$S2z!vJ0A!yZ:A!yZ:A!yZ:A!yZ7A!yZBB!tK:B!tK:B!tK:B!tK7B!tK3!sY0C!z}AC!z}:C!z}+A!sZ7!z}8C!z}:C!z}:C!z}7C!z}\EQ2HfD!z}6D!z}FC!z}5B!z}:B!z}BG!z}YD!y::E!y::E!y::E!y:7E!y:@F!t1:F!t1:F!t17F!t11!sW0G!zCAG!zC:G!zC+E!sZ7!zC8G!zC:G!zC:G!zC7G!zC\IQ2HfH!zC6H!zCFG!zC5F!zC:F!zCBK!zCYH!xx:I!xx:I!xx7I!xx>J!so:J!so7J!so/!sU0K!ygAK!yg:K!yg+I!sZ7!yg8K!yg:K!yg:K!yg7K!yg\MQ2HfL!yg6L!ygFK!yg5J!yg:J!ygBO!ygYL!x^:M!x^7M!x^<N!sU7N!sU,!sS0O!y3AO!y3:O!y3+M!sZ7!y38O!y3:O!y3:O!y37O!y3\QQ2HfP!y36P!y3FO!y35N!y3:N!y3BS!y3YP!xD7Q!xD:R!xDAR!xD:R!xD+P!sZ7!xD8R!xD:R!xD:R!xD7R!xD<!sa/S!uLAS!uL:S!uL+Q!sZ7!uL8S!uL:S!uL:S!uL7S!uL9!zhDUQ2HfT!zh6T!zhFS!zh5R!zh:R!zhBW!zhG!zb/U!wgAV!wg:V!wg+!sZ8!wg8V!wg:V!wg:V!wg7V!wg:!s_/W!u':W!u'+U!u'4W!u':W!u':W!u':W!u'7W!u'7!yjDYQ2HfX!yj6X!yjFW!yj5V!yj:V!yjB[!yjSY!wF:Z!wF+X!wF4Z!wF:Z!wF:Z!wF:Z!wF7Z!wF8!s]/[!ti+Y!ti4[!ti:[!ti:[!ti:[!ti7[!ti5!y/D]Q2Hf\!y/6\!y/F[!y/5Z!y/:Z!y/B_!y/S]!w++[!w+4^!w+:^!w+:^!w+:^!w+7^!w+6!s[/_!tK:_!tK:_!tK:_!tK7_!tK3!xODaQ2Hf`!xO6`!xOF_!xO5^!xO:^!xOBc!xOSa!vf:b!vf:b!vf:b!vf7b!vf4!sY/c!t1:c!t1:c!t17c!t11!woDeQ2Hfd!wo6d!woFc!wo5b!wo:b!woBg!woSe!vL:f!vL:f!vL7f!vL2!sW/g!so:g!so7g!so/!w;DiQ2Hfh!w;6h!w;Fg!w;5f!w;:f!w;Bk!w;Si!v2:j!v27j!v20!sU/k!sU7k!sU,!v_DmQ2Hfl!v_6l!v_Fk!v_5j!v_:j!v_Bo!v_Sm!up7n!up,p,3HLbg00J]p,!#z;$p,1pp,3PBL!uM&AQ1BQ1Cp,1SO2S2{!s5$!sQ$g00KeO2S2|!$2`&GQ22O1S2}O2S2~O2O2S30!sl/g00M3S31p,1pO1O2S32!sv%Q!s:'!tJ&2S33Q!si'4!$/+$NFQ1BQ2|!sR+O!sc$33!tj%!xd$g00N`S35p,1FQ2nQ1q!vn%!s8'gQ1J!s81:Q1GQ17!w?$!s:&!tZ2!#;I'S36O2S37!yGDrQ2Hfq!yG6q!yGFp!yG5o!yG:o!yGBt!yGJ30Q37!v3$4Q36!uUDvQ2Hfu!uU6u!uUFt!uU5s!uU:s!uUBx!uUK4Q36!{R$T!{6-2LTO2S38!{7'2LT!$1&0!$0m&2p!tV$!s$+S39O2!z[$S3:O2p,3HD!t#0D!t#$;!t#+D!t#/n!sk'<!sk+=O2p,4HSPH!sY%g00Oog00QIO2!v_$O2g00Rkfx!sn$PO1S3>!s:$SMS3?Q1EfxQ3>!{u&>fx!sB$T1S3@!s?&O3Q3@fy!sK%2ZQ!s[%z!s[/z!#9@Dp+01AQ2Hp+01!#xf5!s=,!xpA~!xp5}!xp8ZQ1@f2f}!~~$>Q1~f}!#3p+1KO1S3AO2S3BO2O2n010!s#$20000!yN?p+01!#yJGf1Q1Ef{Q!w3&TNS3Cg00ToS3Dg00V=S3EQ2Df~g00WIS3F!ux$g00XSS3G!$Ko$Y0S3HQ1@p,1SQ!s0$!#3e'!s5&1C!s/%g00YPS3Ip,2ds!sD4!z^%!s1'DT!sE2f|!s-&}!ss+[5S3J!ss9Q2w!s83!s/-g00\WS3KQ1@O1O3!s$,S3L!s5/!s$'g00]7S3M!s0$^DS3Np,3lfcp,3ldlp,3d!s2$ddlg00_ZS3O!td&O5S3Pg00a?S3QO4S3RO3S3Sg00bIS3TQ2]g00cWS3Ug00dIS3VQ3>O1S3Wg00eWS3Xg00feS3Yg00h3S3ZQ!s%~!s%<g00hRS3!$Mg$3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44Q3V!|q$!$G~$2S45O4S46Q3HQ3DQ3Tg00i1S47g00iQ!sS'1!$?z3!s+/!$@R4!$@U4!s%p!$J3>S48!sC=!s$QS49O1S4:Q44O4S4;Q3KQ3DO1O3S4<g00jCS4=!#9S%JO2S4>Q!#9i%C!s7&?!#AQ'k4S4@!sR,!#jA&!s+%S4Ag00kTS4BQ1JQ2}O2S4CQ1E!sp,D!s~&2}O2!s?&2~!sl3EQ4?g00l<S4Fg00lXS4G!sw%f1O3pB0000i222HapB0122S4HQ4?Q4F!t''!sx/!sF$IQ!ta%1HO2S4JQ!tV+1H!tV,0!tV3K!s|&!tL%1H!tL,!tF'L!tF10O2S4M!tI1NQ4=p,1SQ1qO2S4OQ!#Ev%C!s7$!s1&4@!sI+!tS3Pg00m<S4QQ!$Nl&4R!t>':O2Q4M!s4';!sa3S!ul'!{a%gO1S4TO1S4UO2S4V!u|,4U!u|+!#:[$!sH%W!sw3X!v/04U!v/5Y!v/0!sh0!sF$Z!ta-:O1S4[O2S4\!tY-[!tY3!sH$]!tY3^!tY1[!tY5_!tY1]!tY3`Q4Q!$Qe'4a!w['y!vr0@!tF3b!s\$l!s\&c!s\'l!s\01!s\3d!um'NO2S4e!z>-N!ue,O!s\3f!z>1N!uZ5g!uZ0!sh0!sF$h!z;$2D!~8'iQ3;Q!~,'!z4$!sB'!tJ3jQ1@Q3Kg00mmS4kO1g00nYS4lQ!s3&o9S4mQ1@f1O2S4ng00oWS4oQ1@O1g0105S4pg010YS4q!s;'1DS4rg011cS4sQ4sg012CS4tg012cS4uQ!sQ&Q4rQ!sG$Q!sB$3GS4vQ1@g0142S4wQ1@Q13O2S4xg014US4yg015<S4z!u+$>O2S4{O4g015_S4|O7S4}g016?S4~Q4sO1Q!t:9Q!t5'6aS50Q1@Q4xQ!s{%!#9b&2O3S51g017DS52Q4{O4Q4|O7O8g017k!s|,tO2S53g018Mf0f2g019?S54Q2ZQ47O2S55Q1WQ2Zg019Yf0f2O2Q47O3dg01:E!#@u$f1O3O4S56i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y=$6!sr$Ef0!v7%57!xl$F!$g-%!uJ$S58!sC$!yS-6f0p+01NfAO2i277__arith!t-$7i287__sat48!s7$8i29!s7&9!s7$9i2:!s7%50!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7%6!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%GQ1Bg01:dS59Q3RQ45O2Q!s1%3WO2O2eQ!#HT%!sD$6O4eQ3CQ3DQ3SQ!#<~+Q4>Q4AQ4CQ4EQ4HQ4IQ4JQ4KQ4LQ4NQ4OQ4PQ4RQ4SQ4VQ4XQ4YQ4ZQ4\Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jp-!{9$3K!}y$Q!~%&Q4nQ!}m&Q4p!}8:;nS5:!sB:<RS5;!sB7f3O6S5<!|z@!|o$y!|r'TO2S5=!|`&S5>O7S5?Q!}jGQ4xQ52!sn&49O2S5@!}P+Q53Q!y8&!ww%!yf%5!|,%i2H4__p!|;%H!vC&1A!#Mp$0!tc$O2S5AQ1Bf1!t&$!|5/!s+$Hf0!#6Q$!|A$O2!s,$p+01LO!t?%!zL%!zA%!z6%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$GQ1B!z0&44!z;+4:!z;5;O4eg01=6S5B!z@%O2O6O6g01=WS5C!sP+!#Go$46Q4<!#43$DeQ5Dg01>dS5E!sa$EQ2D!#SX$!#Pf$AQ3G!yx$!#P\HQ!#PWZ!#PO%f~Q!#OT8Q3MO3Q3PQ3QO4S5FO3S5G!uG';!uP,!#G-'O3S5Hf0O4Q!uw$!uJ%5FQ5HO4S5IeQ5Ig01@8S5J!#c''p+01BQ2aO2S5K!$Vu:!sK&cO2S5L!$Nc$5M!sG6eO2S5NQ2hO3S5O!sG6jO2S5PQ2kO3S5Q!sG6lO2S5RQ2oO3S5S!sG6rO2S5TQ2sO3S5U!sG6tO2S5VQ2xO3S5W!sG51!u<$X!$,--S5Y!sN6!uC$ZQ1mO3S5[!sG6pO2S5\Q1_!w/$!so%]!sN6!u%$^Q1tO3S5_!sG6wO2S5`Q1zO3S5a!sG6}O2S5bQ25O3S5c!uk67O2S5dQ2<O3S5e!sG6?O2S5fQ2AO3S5g!t16!$b]$\!$b]$5hO2S5iQ!$z,$~!#>t,!u[$jQ4FO2S5kO2S5!wx$mO2S5nO2S5oO2S5!v8$qO2S5!ur$sO2S5!w^$uO2S5vO2S5!uj$xO2ftQ5JQ5MQ5xfp!s1$OQ5wfl!s1$QQ5vfh!s1$SQ5ufd!s1$UQ5tf`!s1$WQ5sf_!s1$YQ5rf[!s1$[Q5qfW!s1$]Q5pfS!s1$_Q5ofO!s1$aQ5nfK!s1$cQ5mfG!s1$eQ5lfC!s1$gQ5kfB!s1$jQ4FfzQ1]O4!s$A!vs,!|W$Q59!#3V%B!#3V~!#3V,~!sB&!#4y$!#3YFyQ3YQ40O1S5z!%#R'!u;'L!u;&5yQ3XQ3YQ3zO1S5{Q3VQ29!#BN$|!s\4N!s\0!sT&f!sT%}!sT4P!sT61sO1S5~O2S60!sW4R!t,7m!t,$61!sT4T!sT-V!$k>$62!sL4V!sL-Y!#\`/43O1S6!s'$!sb$5O1S66O1S67!sl4X!sl041O1S68!sL4Z!ug7k!u6%9!sT4\!sz0!tW%:!sL4^!sL,5~!sD4`!t@7x!t@%;!sT4b!sT/g01@SS6<Q69!#V`$62O2S6=!s\4d!t206<Q5|!sW/>!sW4f!sW36;!sW/?!sW4i!sW,45!sD&4F!#go+!s$9S6@eQ6@eg01AaS6AQ5y!}G&Hg01BoS6B!#M?$COS6CO2S6Dg01D]S6EQ1@Q6CQ2`Q5zO4Q3HQ6DQ!s=,bQ5|!s=51NQ5}!sT6iQ60!sT6sQ61!sT6qQ62!sT6JQ67!s=6bQ68!s=6dQ69!s=6oQ6:!s=6qQ5~!s=6vQ6;!s=6|Q6=!u-66Q6>!s=6>Q6?!sk6\Q45O4Q3KQ6!#@K%!s$?S6FO3S6GeQ6GQ5JQ1AQ2{Q1Ep!%3YB!s%~!s%@SO1S6H!#cXA6IO1S6J!sLA!s$CS6KO1S6LO2S6MO2S6N!|F$AQ32Q1E!#9\+!sH%OO2S6P!sH&!#Yf%!{`$Q!#Z^%!sM%RO2S6S!sM0!#:5'O2S6T!t%$!#:G'1GQ6JO1S6UO2S6VO2S6!#BY$AQ!t#+2qO2S6XO2S6Y!tp'8!x1$2LT!tE&ZO2S6[!sD';!sD%D!sD'\O2S6]!s~33>O2S6^O2S6_!u#/!#Bt$2S6`Q1E!#;[$1TO2S6aO2S6b!sQ3AO2S6c!sQ&A!#bK&2Q!#i7&S6dO2S6eO2S6f!v71J!v7-g!v7$J!v7/!xS$hO2S6iO2S6j!u731oO2S6kO2S6l!t#02wO2S6mQ1EQ2w!uz&nO2S6o!si4!{h$6K!tw%pO2S6!w4$r!sO7QO1S6sO2S6tO2S6u!sJ66HO1S6vO2S6!tR$x!tf/g01E=S6yQ1@Q3[Q3MQ1CO4S6zO2S6{Q1EQ6zQ!tS%|O2S6}!uK0!s^&ZQ3[O1!sc,~O2S70!sc$~!sc%71O2S72!sc7\!s^+73O2S74Q1EQ73!s^&5O2S76!s^7]!s^,7O2S78!s^$7!s^&9O2S7:!s^7^!s^,;O2S7<!s^$;!s^&=O2S7>!s^7_!s^,?O2S7@!s^$?!s^&AO2S7B!s^7`!s^,CO2S7D!s^$C!s^&EO2S7F!s^7a!s^,GO2S7H!s^$G!s^&IO2S7J!s^7b!s^,KO2S7L!s^$K!s^&MO2S7N!s^7c!s^,OO2S7P!s^$O!s^&QO2S7R!s^7d!s^,SO2S7T!s^$S!s^&UO2S7V!#K&$7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2Q5JQ2{Q6M!#]h~!#]h^Q!#]c8!#\PA!#]:$!yn$pQ52Q4x!#]@&7qQ5<O7!#]@'7q!#\cB!#\[$S7r!#\^'!xW%f0O2f1O2Q1D!#\T4S7s!#\W%!%J08!#zM'h!#;137t!$1A&7up,1SfP!#]0~!#]0/!xr~!xrw!#c7B!#m-17tO2O3Q52g01EYS7!yA/JO2S7wQ10Q22O1O3S7!yH'!yB-!#dLK6LO2S7y!z2+z!yzK{!#cZ/BQ1Ff0Q!y#+O2!%U'$!t,%|!z47}f0Q2{!yM~!yM6O4Q5JQ6PQ7oQ5JQ32Q6O!ya~!ya$!y^Y!x/@7p!x/$!xf'!#3$M!wx$E!~q&!~m2f0!$CG,4HPB0O!#nY$!w]&S7~!s/$!~/~!~/~-0!s%+!u{$!s%-3HQ4kg01F<S80g01FhS81!#Q@$GQS82!sJ$_O2Q!s<$Q!s7&]O2!s1'[O2O3S83O3g01H:S84O2!xb'O3!xd'g01HfS85!sj$5!t-%IDS86!xU$f2Q!#{@$4O2O4f1!sI%Q!sD'3!s625!sT&5O2S87!#^1%!#4JY!#pv87O6!#4bJ!#|&$ZO2S88O3Q52Q!#4B'S89!#4E-!#<#l!#;t%!tI%LO2!t>+:!uG;8O6S8;!t\E!}1F88!t=+<!uS~!uS%!%b^%!uX,=!uX;9O6S8>!w6~!w6'2!ta3?!ta;:O6S8@!#4R-zO8!s$'!#vABI4__x!$E+$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x!s^%L!#:@$i2M4__p!sd%Mi2N4__p!sd%Ni2O4__p!sd%O!~y?1Af5!#:|&f3!#@|&8A!$Xx%BQ1C!}9%Bf7!$0B&f5!sD%8Bf:!s0+<!#;X$5Q6L!$/;0!s+8!#;m&I!s+$J!s+$K!s+$L!#<,$!s+$M!s+$N!s+$Of0Q3:Q3=Q7uQ32!$J_$3PBLp,2DT!#hz%!#8+%fLfP!#80$L!$NB$!$OI$O!#7a$!#<s~!#<s-SQ7n!s/$QQ6Rg01IbS8C!w:$Bg01JP!s1+KEO3S8D!#Kh$8EQ54g01Kjg01LPO2S8FO4S8G!sq$WQ7m!s/$TQ6V!#=o~iQ4jQ7rQ!#Gb$!#Yr-4]O2!s5,p,4HLBr!#@n0S8H!s/$!#G@~!#G@~!#G@~!#G@3!#F'$!#G$$!#Fu$1:O1O3!#Fr^U!#4h'!#FlH!$'E34]!#Fa,U!$'B96T!xvDI!s/$!|t~6YQ7l!|t'XQ8EQ!|=%J!s:$[Q7kQ5JQ38Q6Z!|=~!|=13:!$W|%3HLT!v03K!s/$!#PB~!#PB~!#PB~!#PBB39!#PB%Q!#Ow6!#O?J!#O<6!$`E'O2Q!#O26f0Q38!xB>L!s/$!{L~6]Q7j!{/$;Q6\!{/~!{/2!$FD$!#<2$!uk3M!s/$!{/~!{/~!{/~!{/G<!{/|<!{/E;!xB>N!s/$!{/~6_Q7i!#7U&^!#7U+O!s:$bQ7h!s/$`Q6a!#@l~!#@l1p+01QQ1T!$?%$Qp+01O!#`w~!#`w~!#`wl!$D1+5>!#^sI8P!t=&5AQ1U!#^S58Q!$C:-Q!w7~!w7<!zG&fQ7g!s/$cQ6e!#Gp~!#Gp21Fp+01R!$^B%O!uy%Rp+01!#h'~!#h'~!#h'~!#h'V1HO2O3!#G|3M!#G|/S8R!#H#Ud!#H#QS8S!#H&0!#7N$!xj+O2S8T!#H5%d!#H56S8U!|@/RO2S8V!yH/S8W!tE$!|F~!|F0jQ7f!s/$gQ6i!|F~!|F6!$$v-!v_'!s:,p,3Hsn!#:p2X!s/$!|T~!|T~!|T[!{@Xh!#PAX!z|+h!#P3:g!wiCY!s/$!zr~6lQ7e!#?[&k!#?[+Z!s:$oQ7d!s/$mQ6n!#p:~!#p:y!#5S%!$d]'2!s%O!$v<RRO1!s$aS8[O!$[w&2vO2S8\!#G1$!#rK4!#f+Dg01M6!{0&8\O3S8]!{&JS8^!vN$BQ1FQ8[!tY$!#s8$!$4x$uf1!tm&_!{>1S8`f0p,2spfH!#sD0!s+$!#3o~!#3o{!zSv!$aN$!#<m-4T!#<m,!xRI8]Q4yQ!#}R'!#xIGBf0Q4W!#hx$8_!#h[0!$j}$!%3<$5HSP47!#xN18a!s/$!#49~rQ7c!#49&q!#49&!s7$uQ7b!s@'t!s@0xQ7a!s@'w!s@0}Q7`!s/${Q6|Q!#h+&Q8DQ6zO4!sN+72Q7_!s/$0Q71!sN1~!sN/6Q7^!s/$4Q75!sN073!sN/:Q7]!s/$8Q79!sN17!sN/>Q7\!s/$<Q7=!sN1;!sN/BQ7[!s/$@Q7A!sN1?!sN/FQ7Z!s/$DQ7E!sN1C!sN/JQ7Y!s/$HQ7I!sN1G!sN/NQ7X!s/$LQ7M!sN1K!sN/RQ7W!s/$PQ7Q!sN1O!sN/VQ4F!s/$TQ7U!sN1S!sN'!$Z8@S8b!sC=!$::-g01MYS8c!$ZS%C!$ZS~!$ZS+!$En$!s1+A!$ZVG8dQ3zO2S8e!}N&e!}N$O!$Ab08cQ8dQ3{O2S8f!sO&f!sO>|O2S8g!sO&g!sO>}O2S8h!sO&h!#j;$!sO8~O2S8i!sO&iQ2q!sO:40O2S8j!sO&j!tI=41O2S8k!sO&k!sO>2O2S8l!sO&l!%B8$!sO83O2S8m!sO&m!$p5%!sO66!sO$n!sO&n!#L$$!sO84O2S8o!sO&o!#D7$!sO85O2S8p!sO&pQ1o!sO;6O2S8q!sO&q!w`>ZQ66O1S8rO2S8s!sW&sQ6p!sW=8rO1S8tO2S8u!sW&uQ6s!sW>tO1S8vO2S8w!sW&wQ6v!sW>vO1S8xO2S8y!sW&y!taAxO1S8!{G${!sW&{!sWAzO1S8!z~$!%6N%8}!sWA|O1S8~O2S90!sW%90!sWA~O1S91O2S92!sW&2!sW@91O1S93O2S94!sW&4!sWA3O1S95O2S96!sW&6!sWA5O1S97O2S98!sW&8!sWA7O1S99O2S9:!sW&:!sWA9O1S9;O2S9!$#s$Q9<!sWA;O1S9=O2S9>!sW&>!sW'!$`;D!s$9S9?eQ9?eg01NcS9@!t9$HQ6Bg01P2S9AQ1@O2S9BQ6EQ!s4$Q3zQ6LO4S9CQ3HQ!s@0{!s@&D!s@4|!s@&E!s@4}Q6UO4S9F!s@4~Q2qO4S9G!s@340!st&H!s@41!s@&I!s@42Q3>O4S9J!s@43Q1TO4S9K!s@363Q6dO4S9L!s@44Q6hO4S9M!s@45Q1oO4S9N!s@46!tj&O!s@38rQ6pO4S9P!s@4tQ6sO4S9Q!s@4vQ6vO4S9R!s@4x!st&S!s@4z!s@&T!s@4|!s@&U!s@4~!s@&V!s@391!s@&W!s@43!s@&X!s@45!s@&Y!s@47!s@&Z!s@49!s@&[!s@4;!s@&\!s@4=!s@&]Q3KQ9BO1S9^!#>86!s$ES9_O2S9`eQ9`Q5JQ1!$NE+Q!%OG<Q!%OB'Q3[f0O7S9a!}j&a!#;u%S9bi2P1xpB112!$ai$!t%T!$[,$!t-%c!t-&c!#8}%S9d!t%%S9e!t+Y\!t#%!#@l%9f!t#+g!t#'h!t#Y]!t#%!#@J%9i!t#+j!t#'k!t#Y^!t#%!#@$%9l!t#+m!t#'n!t#Y_!t#%!#?^%9oQ2!x2&p!t#'q!t#Y`!t#%r!t#&r!#@6%S9s!t#'t!t#Ya!t#%!#?\%9uQ2R!t#%v!t#'w!t#Yb!t#%x!t#&x!%RR,;!#Y'%9y!t9%z!t9'{!t9Yc!t9%|!t9&|Q1GQ2=O1S9}!t/%~!t/&:0!t/Yd!t/$:1!t/%:1!$hf+!s%?a!#[t;:!#<C$:3!tf'4!$_N$:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2!$Jg$PQ!tv,f0O2Q9bepB012PQ5JQ9eQ:=!sO%QoS:>!ub%!sN%d!sN/hQ:<Q1@Q!sI%dl!sI%g!sI/kQ:;!sI+d!sl'j!sI/nQ::!sI,!sl'm!sI/qQ:9!t_%SMf0O1Q9p!sE/tQ:8!sE%U1!sE%s!sE/wQ:7!sE%VS!sE%v!sE/{Q:6!sE%X7!sE%z!sE-:0Q:!$N=%Y[!sE%~!sE/4Q4F!sE%[?!sE$:3!sE'!#R;:S:?!yg2g01\aS:!%9{&E!#Qv~!#Qv0B!s1,C!#QvG:A!#9j$3S:B!{?&B!#9j%!#9b8:@Q:A!#9C,3S:C!s_&C!#6@%!s_@\!sZ%D!sZ&D!sZG]!sZ%E!sZ&E!sZG^!sZ%F!sZ&F!sZG_!sZ%G!sZ&G!#7_%!sZ@`!sZ%!%ZS%:H!#7:%!sZ@a!sZ%I!sZ&I!#6m%!sZ@b!sZ%J!sZ&JQ!#66$!sZ@c!sZ%K!sZ&KQ!#5a$!sZ@d!sZ%L!sZ&LQ!#4U$!sZ&!#JY:S:MeQ:Meg01]lS:N!{`&D!{`~!{`2A!{k0!{`G!#H%33[Q3!%%l%!s=0!$uv%6v!sB6\!s=9]!s=9^!s=9_Q2!tF7`Q1o!s=6aQ2R!s=6bQ9y!s=6cQ9}!s=6dQ:2O4Q!#Fg:S:PO2S:QeQ:QQ1]g01_;S:R!%E`%D!y@$K!#O`$`JS:SQ2ZO2O1S:TO4S:UeQ:UQ5BQ6!s%%C!#P#$:VQ9AO2S:WQ:WQ6BQ!s7$p-0f0!sM+p-0f1g01aVS:X!%vG%6EQ1=!u/$_Q1F!%<{+K!yt~!yt2H!s1,I!ytIYf1!#q,$O1f2O4O2i2Q1yi2R1si2S1kn200112Q00012112R12Si2T1ai2U1n!sD&T!sD'Q12UpB012TO2g01baS:Z!v<&!v&%F!v&~!v&2!s1-D!v&I[Q3KQ:WO1S:\O3S:]eQ:]Q54Q4l!s=&^Q:\O2S:_Q1WQ:^g01cmS:`Q2Dg01e:S:aQ43Q47Q3HQ2ZQ2]!s/&47Q3KQ2Z!%3|$S:bQ3KQ1?Q6C!#BA$cg01f_S:dQ2GQ6FQ9_g01h1S:e!vK~!vK/D!s1,E!vK:S:fO2Q:TO5O7Q!v?%gdQ:gg01hQS:hp,2fxQ2DQ!u{%:bQ:c!uB%Q:T!z[/!u?~!u4$!s1'F!u?<iQ3M!xe%Q2G!&%&%GQ2Ig01ibS:jQ3VQ2JO1S:kQ3HQ6CQ3Y!%,S%!s4+!#6l$O1S:l!s<&67!sE-]O1S:m!s7-^O1S:n!sQ'9!s@'VQ2VO1S:o!sQ-aO1S:p!s7&5~!s@-cO1S:q!s7&44!sI'z!s}'8!s/'0!t-+g01k1Q11Q!'84$!u:+5|!sR'!s8'62!t8-l!sO+6;!s=-n!uz0o!sK,=!s/'>!sF-r!sT0s!s4+45!s/'4!sF-v!st,?!s/':!t|'}Q3K!|=%3!s$KS:r!s?;sQ3Kg01kOS:tO1Q8xQ!#9o$!#a6'!#`}'!#`l'!#`['!#`J'!#`9'!#`$'!#_o'!#_^'!#_M'!#_<'!#_''!#^r'!#^a'!#^P'!#^?'!#^-'!#]u'!#]d'!#]S'!#]B'!#]1'!#\x'!#\g'!#\V'!#\E'9]!s/&!#?=-6p!#?==p!#?=8p!#?=8p!#?=8!s=7_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=%!#dQZ!s$cS:uQ3KQ:SO1!#EY$Q:SQ:S!#ET$v!sA3WQ6C!sA%wO9S:xQ5H!#Am%54!#F=$l[S:yQ4l!%eN$2S:zQ6EQ!s9,Q!s[$O4S:{O2Q1WQ:zg01mjS:|!#=&+47!#=,%!#?O,Q!#?J$:i!#=s%S:}Q!%f]&8Q:{O3dQ55g01o1S:~Q16f0O1Q16f1O1Q1!%S4$6f2O1f1f0O!&Ji$@g01oOS;0f3f2O2Q!s/$!%xP$;!'`@%!sN%Q;0!'JH$!s/%0O2!sh&6f3O1!sA$!&<u%S;2Q;1!sB&4O1!t$$!sB&g0209f2!tO%f0n20!&>,&12!s-%0i2V2b!$vf$Vi2W2b!%ns$W!s+$US;3Q!uR4;!#P[$V!s+$W!s+$US;4f0Q1<Q2HQ1_Q2GO1S;5Q54Q1@Q2G!w@%!uM$!sK%!uO$Q1<Q;5O2O3dO4i2X1!$ph$XS;6f6f5f4f3f2g020]S;7Q:^Q:\!s+$!#G`0I!#G`~!#G`0F!s1,G!#Az:;8!#Gc0;9f0O3i2Y1l!vr$Yf1Q:`!z97}O7f0O6ON!&E$-g021;S;:Q;9g022FS;;Q:xO1S;<!yl%AQ2YQ1WQ2ZQ!'Q6$23PS;=g024^Q6Fg025lO2S;>Q;<O2O2Q2]O3S;?!%Zl%!&Cb'!'-j5!tM%75S;@!#PG%HQ;9Q:xO4!&Fg:I!#Dc%!'133!%[y$!u;$8?S;A!u;&BO2O1g029GS;CQ;9!sb$g02:TS;D!sJ&EO3!&GF%!#WR$!ve$1!&HG1;:!x}&J!x}~!x}2G!s1,H!#M_G;FQ!w}0!wL5L!~l'G!wO2Q!wJ+IQ;F!wJ@J!wJ&I!vT$S;H!wM5FQ!w@%Q;CQ;!|T&!w-:!&LMFK!t@&J!t@&I!&LP3J!&LPD!tT$!&LS3!v{$!%b_02P!s>3!&Kv:M!vl'J!vl/!#^4+!y`'f0!y\3L!y\~!y\2I!s1,J!y\IK!y\CN!un'L!y\<KQ;K!y\@L!xB&K!xB&M!y\5K!y\/K!s|&!y\3!vu0M!vu~!vu2J!s1,K!vuINQ;<f1!vu51X!#=;$S;O!v~&O!s5%P!#6,3!v~,LQ;N!v~@M!v~&!'98$S;Q!v~+1!v~'N!v~/!&+'$!v~3!}TGO!t8&N!&V{8N!}QIM!}Q8L!}Q:L!}QCQ!&\tI!yQ+O!yQ~!yQ2L!s1,M!yQGQ;<f3!yN86!y?%R!uk&R!s5%S!yN>O!ue&P!ue~!ue2M!s1,N!|8IT!{@@P!z-&O!{@&U!z1+4!{@'T!{@/T!sS%!{@3!vl57!v]%V!vl&S!s5%W!vl>P!vl&Q!vl~!vl2N!s1,O!vlIX!vl@Q!vl&!'?3$S;Y!vl+5!vl'X!vl/!v9$P!vl1!#3+FS!t6&R!#3+8R!#3+HQ!#3+7P!#3+9P!#3+BU!xQ%Z!#3/E!yB29!s`%[Q!sc3!y60S!y6&T!y6~!y62Q!s1,R!y6I\!y6@T!w~&S!y6&]!x%+8!y6'\!y6/\!sS%!y61!v2/T!v2&U!v2~!v22R!s1,S!v2I^!v2@U!v2&!'@e$S;_!v2+9!v2'^!v2/^!sS%!v2-!|@GW!t4&V!|@9V!|@IU!|@8T!|@:T!|@CY!#<FJ!x]'V!x]&W!x]~!x]2T!s1,U!#<NG!xZ?X!wL&W!xZ&`!wO+<!xZ&!uV%X!uV~!uV2U!s1,V!{5Ia!zL/a!uE%!zL0!ur9Y!ur&!'BI$S;b!ur+=Q1_!#q`$;c!sH,O4S;df!&ZI$P!s{0!sa3!vU+Y!vU~!vU2V!s1,W!vUIeQ:k!vU+e!xT&KQ:t!|4$!vZAZ!vZ&Y!vZ&f!uw+>Q!vR%!s@%O4!|Z%ef0O1Q;dQ;3Q!#^''KQ;c!#]{&J!#]{2K!#]{+c!#]{%!#]v&g!#:G&Y!sP$JQ1]Q1^!s2%O2dO3Q;cO3S;hQ;7Q1=Q;c!~C$!u@9\!u@&[!u@&i!u@+@!#3i$!s?%O4i2Z1b!xk$Zf1Q2Kf0O6!s{;[!s{&Z!s{&j!s{+?!#56%!s@%O4g02;]S;k!#6-C]!sy&!'D-$S;l!#613\!#61H[!#617Z!#619Z!#61B_!#>i$m!#64@f@Q5J!|B1!w/-!u7&[!u7D!{E$ZO6S;n!tz,!'v6$LO2S;o!u+&YO1O3S;p!sK3OO2S;q!sK1r!sK3SO2S;sQ2WO3S;t!ul01XfB!uf%u!uu&^!#9$4S;vO2S;wO2S;xO2S;yO2f0Q5JQ;nQ;yQ!&7[$!t@/aO2S;z!&Q&-S;{!w;$z!sQ3eO2S;|!&Pg$;}!sD3jO2S;~!&Pd$<0!sD3lO2S<1!&Pa$<2!sD3rO2S<3!&P^$<4!sA0tO2S<5!&PX$<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<!s}21cO2S<=!&Ps/<>!sK3eO2S<?!&Pp$<@!sD3pO2S<A!zO/S<B!sK3!u5$C!&Pj$<D!sD3wO2S<E!&Pg$<F!sD3}O2S<G!&Pd$<H!v73!ub$I!&Pa$<J!sA0?O2S<K!&P[$<LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<R!&&e$;{Q<;!#4F%!yX%\!+-f%=!t$%f0!xv/!#3v$S<Sp!#OL$zf8Q2aQ!&hE$2[Q2aQ3H!za$S!s/'O!s/&!&R#$9}Q1]O3!sC'LQ3KQ2!{`$!s$%S<T!}^%S<UO6!}[$zQ<:!tp3c!tp12d!ti,Vp!#]~$yf8Q2c!ti-cQ!t&,W!t&%;}Q<9!t&3e!t&2h!t&,!sI$GQ;|f8Q2e!t&-e!t&-Y!t&%<0Q<8!t&3j!t&2k!t&,Zp+01CQ;~f8Q2j!t&-j!t&-[!t&&2Q<7!t&3l!t&2o!t&,\f~Q<1f8Q2l!t#-l!t#-]!t#&4Q<6!t#3r!t#2s!t#,^fzQ<3f8Q2r!t#-r!t#-_O!sv4t!sv2x!sv,`fyQ<5f8Q2t!sv-t!sv-aO6!$y_/5JQ<>Q<R!t321c!{&6D!{&0bfuQ<=f8Q1!y<-1!y</c!v3&@Q<Q!t-3!y<21m!t#,dfqQ<?f8Q1!y9-1!y9/e!t#&BQ<P!t#3p!u/4+01[!u//ffmQ<Af8Q1p!t--p!t--g!t-&DQ<O!t-3!x<21t!t#,hfiQ<Cf8Q1!x<-1!x</i!t#&FQ<N!t#3w!t#2z!t#,jfeQ<Ef8Q1w!t#-w!t#-k!t#&HQ<M!t#3}!yF25!t#,lfaQ<Gf8Q1}!t#-}!t#-m!t#&JQ<L!zG37!t#2<!t#,nf]Q<If8Q27!zG-7!t#-o!{?5?!sv2A!sv,pf\Q<Kf8Q2?!sv-?!sv-q!{?1!{C$;neQ5JQ;pQ;xg02<7S<rQ1=Q;o!#IM/\!#IM~!#IM0Y!s1,Z!#IMG<sg02<US<tQ:sQ2L!ue$1!#A%+f<Q2LO1S<uQ54!v\$!#AC'2S<vO6!ut$7!s@,ZO1Q<f!sS0Z!sS%w!#;R&!sN+!#=9,eS<xQ!+8f$LO2S<yf0O6i2[1!%5&$[!w-$rQ;wQ!w%&q!w%&<sQ!u2&O!u27OO1S<zQ!tx%r!tx7!tF+OO2S<{f0O6!tA-tQ;v!tA's!tA4S!tA&2Wf<Q2SO1S<|!uq&2WO2S<}O6!sj$!tE$2W!z=0W!z='Q<}!v9&2W!s=$e!t`&SO2f0O6S<!&2,$[!#E3$f:f1g02=_f1Q<TQ2\Q55f0O5O2i2\2Hr!s{$\!s+$0S=0!zp/i2]3Hms!st$]!#M6$i2^4__rc!s4$^!s\$]i2_4Hinv!s4$_f1f0O2n211100001012!$-W%!sF$Xi2`3Hf!tE%`!sSEa2H!+S'$a!sRC!s+$1!sL'0!sL-12P000i2b1e!u-$bi2c5Hacc!uQ%ci2d4Hac!uK%di2e4Hsok!s4$ei2f3Hfb!s3$fi2g3Hv!s3%gi2h5Hpin!sk%hi2i4Hsc!&~U$ii2j3Hs!sx%ji2k2CD!tn$k!$0|$BQ3>f{!#C;$1!'1b$~f|Q3BO2S=1O2S=2Q1EQ=1!&S}$=3g02?0!sH$Q1J!%B7r!sz$3AO2S=4!'33+3AO!tS$1C!tf&5!#KN'000S=6!'36/3A!'363=7!'36/!sk%8!#L;,2S=9!%C]5!%CZ2!&5q%!%C_+!&1~D!%Y7/KO1O3S=:!%CK&!%Bl9Q=5f!x+%!%G@~B212Gi2l!'+A%!tJ%li2m!s7&!'-&$mS=;!xTr=4Q=6Q=7Q!w:81!%Gqt{!&Ld0=<!%GdGg02?\S==Q1@Q=:Q7w!%M}1!%GtHQ3>f0O2S=>Q1Bg02@?S=?!|K%!&MH$!zD-!'4&%PfCO!%M/~!%M/,!s+$l!s+$mO5g02@\!~9%3>Q!xf~!xf6!%k+f!%ZJE!x=+4{!%cQ+!%ZMN5A!%ZM$!x3%!$oj'!x1+!s+$!'/~/P!%ho$Pp+01NO!%ho~!%ho,!s+$!xG+!#\Z$=2Q=3O2!'7%%5GQ3TQ47Q3UQ3WQ45O4S=@Q!'PV&Q2]!s@$VQ1TO1S=A!sH&B!sH34:!&r0%44!#7O$3WO2S=CO4S=D!$FJ'3S=EO3S=F!yj~!yj0!%oy$!#89%G!wT,OO2Q=!'OL'~p!#vk$!sL$H!x8-000S=I!#4A^!#3lIQ4{Q4yQ51!#3\M=>Q1EQ3>Q58!#3F6RfE!#3F~!#3F:i2n!#90%!u3%nQ1EQ59Q5F!y%$!s1&45O2S=J!'7E'p!'3z&=@!'>]+5GQ=BQ=E!yC~!yC/=GQ!xZ'!#45~!%bK$1Q52Q!'>''!#4&SBQ58!%|W$!#3{3Q!%o/~!%o/-!s+$!xd&!s+$nQ1BQ=J!xQ&=AO2!xN6B!xN1!~z+!xS~!xSt!%v\<}!%_zJ!%vi+{O3S=K!x}$@!&>k[57O!'wN%f!#Hq$!'C0@J!#5J%R!#5J%LO2Q=LfD!#:6~!#:6:!s+$!yQ$!yN&C!#3++:!yY8DO4eQ!'CF$5G!'CF$O6!'@J1!#:=$=@Q=FO3O4S=MeQ=MQ!'CA1AQ5y!#gU$3D!zJ$!s/%B!se,!'A[,O3S=N!'A]0AQ5yQ=NO4S=OeQ=OQ!'AX1C!#oT$=PQ!'AX=C!'AX$=Q!'AX$=R!sG6eO2S=S!#oo$=T!sG6jO2S=U!#or$=V!sG6lO2S=W!#ou$=X!sG6rO2S=Y!#ox$=Z!sG6tO2S=[!#o~$=\!sG51!u<$]!#oc/=^!sN6!uC$_!#of$=`!sG6pO2S=a!#X6%A!so%b!sN6!u%$c!#ol$=d!sG6wO2S=e!#oo$=f!sG6}O2S=g!#or$=h!uk67O2S=i!#ou$=j!sG6?O2S=k!#o{$=l!sG55hO2S=m!%#v$p!'#u$!'AM/=n!%<y$=oO2S=!uq$qO2S=!uS$sO2S=!w?$uO2S=vO2S=!uK$xO2S=yO2S=zO2S={O2S=|O2fuQ5JQ=RQ=|fq!s1$TQ={fm!s1$VQ=zfi!s1$XQ=yfe!s1$ZQ=xfa!s1$\Q=w!'AX$=^Q=vf\!s1$`Q=ufX!s1$bQ=tfT!s1$dQ=sfP!s1$fQ=rfL!s1$hQ=qfH!s1$jQ=pfD!s1$lQ=o!'AX$!uc$f{!'AMO=!'>+&8dQ!'?V4=Q!sD-!'?>3=S!sD-!'?-3=U!sD,!'>s4=W!sD-!'>c3=Y!sD-2!sD4[!sD-!'>33!|3$!sD'!'>'3=_!sD-!'=s3!{~$!sD'!'=k3=c!uf-!'=k3=e!sb-!'=[3=g!sD-!'=C3=i!sD-!'=03=k!sD-!'<u3!{e%!sD%!'<uN=}eQ=}eQ6AQ8d!|]%6FO3S=~eQ=~Q5JQ!'4c$!'4G$!'3~$!'3G$!'31$!'2q$!'2Y$!'2C'!'1c-TO2S>0O2S>!$je$A!#J@+BO2S>2!sQ&BQ6dO2S>3O2S>4Q7gO2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><!'#4|!#La@!#=o%>=Q8V!#LW2T!sB$!#LT1>>!&2H1!&|W%T!#>Q~!#>QA!vO~!vO->=Q!us,{Q!&x}-!us~!usC!%z7%PQ><Q!&y7y!v/A!&w&~!s+$!xZ~!xZG!&kS-!#Gp&!&wT5Q80!&w40`O2Q83O3Q!&vz8Q!&vu,!&vB'2!s624Q!&vH$!&v{C6!&v{%6O2!#;\%!#KaX8;Q!&uu]8:Q!&rK~!&rK&2=!&;A'Q!&r$/!&<M:!&uhZ!&u-<;O6!vD]!&tI;<!s|0!&tF-!#OOGI!s+$J!s+$K!s+$Li2o4__x!sF%o!#Ou%B012M!s+$N!s+$Oi2p4__p!sr%p!{WE1Af6Q!&sy06O2S>?f8!s:%>?!&so$E!sA&!s:&=!s0+?!sD$f6!&t'H!#QR0!&t1:o!#Qp$!s+$!&t7/!s+$p!&t='!#=@$U!#=k%@!&tM,+01U!&tR<PfTp+01S!&tW6!#4|$!#8M~!#8M@SQ>;Q!&sy'>:!s/$!&syu!#6-@!&sL~!s+$!#8Y~!#8Y@!&p#~!s+$!xD7YQ>9Q!&p$'>8Q!&p$y!uqB!&oh}!s+$!xD~!xDC!&lw}!s+$!xD7]Q>7Q!&m1y!ueB!&lq}!s+$!x8~!x8C!&j$}!s+$!x87_Q>6Q!&j%$>1Q>5!s;$cQ>0!#KX~!#KX:!#NM%>!$`|$p+01S!#NQ~!#NQ~!#NQW8PQ!&h{0U!#|7$!v%~!v%H!yB%>4!&i5%>2Q>3!y6~!y6C!&iG'V!&iG0Vp+01!#Ts~!#Ts~!#TsX8SQ!&f'0V!v%~!v%N!#3d%!&f7~!#6KA!&e[}!s+$!#8v~!#8vA!&cC}!s+$!x87lQ7eQ!&cD~!&cD%!{[H^Q!&^P+L!$+#~!$+#:!s+$!xd~!xd7!&[n}!s+$!xd3!&UkJQ8cQ:O!&St$>!$EM%>A!&N@9:O!&St$>!&%K%>B!sO>|O2S>!&%;%>C!sO>}O2S>!&%0%>D!&St9:O!&St$>!&$}%>E!&St9:O!&St$>!&$r%>F!tI=41O2S>!&$g%>G!sO>2O2S>!&$\%>H!&St9:O!&St$>!&$Q%>I!&St9:O!&St$>!&$F%>J!&St9:O!&St$>!&$;%>K!&St9:O!&St$>!&$0%>L!&St9:O!&St$>M!sO&M!ul=8rO2S>!+W_%>NQ!&M08:OQ8tO2S>O!sO&O!&Sd9:OQ8vO2S>P!sO&P!&S\9:OQ8xO2S>Q!sO&Q!tI>!zw$R!sO&R!sO>!zN$S!sO&S!sO>!y}$T!sO&T!sO=9!yT$!+_8%>U!sO>!xZ$V!sO&V!sO>!x1$!&hZ%>W!sO>7O2S>X!sO&X!sO>9O2S>Y!sO&Y!sO>;O2S>Z!sO&Z!sO>=O2S>!+`K%>[Q!&R\b>\eQ>\eQ9@!t+$_O2S>]eQ>]Q!&8O3Q:@Q:[!&6X&>^!tR&^!&6XC[!&6X/>_!s_&_!&4lC[!&6X&>`!sZ&`!sZG!&6X$>!&K5%>a!sZG!&6X$>b!sZ&b!sZG!&6X$>!&K=%>c!&6XC[!&6X&>d!sZ&d!&6XC[!&6X&>!&ec%>e!&6XC[!&6X&>!&L$%>f!&6XC[!&6X&>!&ey%>g!&6XC[!&6X&>!&f+%>h!&6XI>ieQ>ieQ:NQ:AQ:PO2S>jeQ>jQ1]Q!&1I'EQ:[Q:TO4S>keQ>kQ5BQ!&0vCQ!&0q=;Kf!&/#1!&-p6!&-f>!%f#2G!$i&%:f!%8+1\O3S>leQ>lQ!&+o&!%dQ2!&+\+!&+n02]Q!&+n,O3S>m!%dz&!s~&ndQ>nQ!&&d3!sN%!&&d-IQ;8!&%55HQ2IQ:jQ!&%$9!&$s4!&$k'!&$c4!&$['!&$S4!&$K'=CQ!%}5;>o!%55&Q8xQ!%pW,!%pG,:wO9S>pQ=N!wC&54Q!%oz3!sF$O4S>qO!%oz%Q!%ou1!vf&!%ou3;8!%ou&>r!$<w'8Q>q!%ou$Q!%l%-Q!%k|7;Ff0!$hu%!%j&5!tF%>r!%j&6Q;:Q;FQ;;Q>pO1S>s!%ix7Q;=Q;>Q>!#=p$2]O3S>tQ!%e#B>p!%8y1!%de9A!tJ&uO!%dm2D!s@&v!%h}I:YQ!u80>tQ!%c-0!ts0J!sV$!ts4I!ts4:YQ!tk,:Y!sb%!tc:!%Fd;!%`|/!%51$K!%7BHJ!%7B7!,rG12P!#3n%3>!$/f%I!$/f%!sN'!%7R'!%cI0!#5m+!vt'!%f9-;N!vp4!t>&_Q!%`;D!v{5Q!xp5N!v{-!%_y&!v{4Q!%cy-N!$wP~!$wP0K!s1,L!$wPG>wQ>s!%cy,!vO+!%cp'Pf!%rt6!vX,MQ>w!vX5!%>3,N!#6E%M!v@$!vo+!%cj&>w!vo->w!sy&v!%cjH!%\H,!zd'O!zdIN!zd8M!zdCM!zd;!y},!%`j1!zo8;:Q;TQ>s!%ak,!w@,RQ!%]hA;X!zi6!%[\+!%_J'X!zi/!x;%!vx4!tK3!%_A&T!xeBQ!{C&R!{C~!{C2O!s1,P!{CIx!zW@R!zW&Q!zW1!%_;&>x!zW/!%_p%!v]0!zU=]!zU4S!zUIR!zU8Q!zU==H!zK?!x:%Vf1O2S>yO!%_&G!xz,[Q!sZ3!xq0TQ;^!zG6!%Ya+!%\m'^!zG/!%Ya%!vh1!s~/U!yq&V!yq~!yq2S!s1,T!yqIz!yq@V!yq&U!yq1!%\j&>z!yq/z!sP%!v/-!yo=`!yo4W!yoIV!yo8U!#5FBU!#5FC!yy%Z!%\cRWQ;a!yS6!%W'+!%ZZ&;e!yS/!%U9%!vJ0!sf/!%Tr+=!%Tr1S>{!%XF8!sY/!tA%!z=%Z!z=~!z=2W!s1,X!z=I|!%XF,>|!u^%!%XF?!%Tm,!%X+&!%Tm&!w{%!%X+$>{Q;gQ!%Vt=!%Tb,!%VZ%!%Ta&!vz$!%VU9!%S/,?!%S/2!%V6E^!|]&]!|]1!{i']!{iI\!{i8[!{iC[!$Ns%}O2S>~O1S?0!{rA`!{rE!%VI5!vv-!%XZK!yH$[O6S?!&>n'!%=~%p!%Pt'?2!sA-q!uS3Z!uS%?3!~A%S?!t<$!%V01;uQ!%Xj2S?5O2S?6O2S?7O2S?8!%Uv&?1Q?8Q5JQ!%SM$!%S-$!%Rn-!%Rd'!w@$S?9Q<PO2S?:O2S?;!%Pp:]!%Pp$!%PS$PQ;zQ!%OR<]!%OR$!%O<$LQ2yQ!%Nz<]!%Nz$!%Nd$HQ;|Q!%NJ<]!%NJ$!%N4$DQ;~Q!%Mr<]!%Mr$<\p+01@Q<1Q!%ME<]!%ME$<^f{Q<3Q!%Lm3]!%Lm$<`fzQ<5Q!%L=9?!vO31!u{$bfvQ<=Q!%K^,?!vL31!ux$dfrQ<?Q!%K-&!w^$!sO3!%K-7\O!%K-+?<fnQ<AQ!%Jl<]!%Jl$<hfjQ<CQ!%J<<]!%J<$<jffQ<EQ!%Id<]!%Id$<lfbQ<GQ!%I4<]!%I4$<nf^Q<IQ!%H\3]!%H\$<pf]Q<KQ!%H+7?1e!v<$2Q?7Q!%H#7]!#9-~!#9-0Z!s1,[!#9-G?=Q<tQ>o!%Gz2ZO1Q<uQ<wO6Q?2!v3'!}\'Q?<!%Ga/[O1!#[{$!sK0!~3-eQ!%GQ$pB!%F1&?4Q?6!%GL2!t\,!%GL+Q1FQ?3!#jD$1S?>Q<z!tJ&?>O2O6!#4x+?>O3!tx+Q1FQ>}!%@U$??O1S?@!zg1!#5L/\!#@d,!zw%g02A!v}%!st%_Q??Q>~!tI$@Q1=!#5R$Q1_O2!#|z~!#|z,!$ah$l!tx$!#gl$!s6$!%/H4n!$ao5!%/BH!$UY>=Kg02Ae!${X&{Q4x!']6+!%;aDW!s+$F!,Hn%!wC%!&Q:$pB!+V'%!u4%o!u4%!,El$!$2]~!$2]:8!yh&?@Q?0!zy$!%N+4?5!%N+2!zy,!%N++Q<|Q!%Mr&!%M3'!%LY0!s;$!%LR%!s+$!%LJ%!s+$_!%KAG`!sLH!%L5c!tl$!%KI$!%Kw%!s+$!%LH$!,Nq$g!s+$!,MT$i!s+$ji2q2Hq!s2$q!t0$kf0O1n200212Z!t1%2!t:$!s'$i2r2b!t9%r!s+$Z!,uZC|Q2Hf{!#D64!s:&!#D3?fz!,oh4y!#D,62Q!s>$!#Lb=f~!#L_Fei2s5HSPH'!uT$si2t4HDT!s4%ti2u4HL!s4&ui2v2_!$[u$vi2w4HPB'!s4$w!wk7!x9/i2x3HS!sS%x!sS=i2y3HL!t<%yi2z3P29!sZ$zi2{3P2!#5`${!%S2D|3P2!uY%|!sSE}3P1!t5%}!sSE~2P8!s2$~!ujD303P3!s3$30!sSE12P5!sR$1!tSD323P1!uU$32!t#E32P!sR%3i343P17!s3$4!t4+0!s_;53P16!sS$5!t4E63P1!we$36!sSE73P31!sS$7!ucE83P1!v8%8!sSE93P1!t$%9!tUC!zE>3:3P!$dr$3:i3;2HK!s2$;i3<3Hd!t-%<i3=3Hsx!s3$=i3>2!s?&>i3?2!s>&?i3@1m!s1$@i3A4regs!s4$Ao").
Qed.

(* ---- the distance code: send_bits (dfc[dc], ddl[dc]) with dc = _dist_code[idx], from +0x4dc to after the bi_valid
   store (+0x60c), with s10 = dc, s8 = 4 dc and s11 = the new bi_valid ---- *)
(*                case cut (                   ): case 1 of dcode_siteA_h (its `destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a ` sentence) as a Section lemma: the
   same statement with the case premise added; the parent's prefix and this case word for word; proof only. *)
(** dcode_siteA_h_flush_fin: a Qed cut of the lemma below (its tail at this point; the statement is the proof context there) *)
Lemma dcode_siteA_h_flush_fin :
  forall (regs : bvmap 5 (bv 64))
    (m0 : forall _ : bv 64, option (bv 8))
    (m : forall _ : bv 64, option (bv 8))
    (s : deflate_state)
    (sx : Z)
    (idx : Z)
    (d1 : Z)
    (HB : BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc F mem0 S p PBL m s)
    (HRC : trees_rod_clearA m)
    (HP : CompressBlk6a_1.PURE PBL ds s)
    (HAG : agree_out (CompressBlk6a_1.GI S p PBL) m0 m)
    (HAG0 : agree_out (CompressBlk6a_1.GIF S p PBL sp) mem m0)
    (Hidx : and (Z.le 0 idx) (Z.lt idx 512))
    (Hsx : and (Z.le 0 sx) (Z.lt (Z.add sx 3) (Z.pow 2 31)))
    (Hd1 : and (Z.le 0 d1) (Z.lt d1 32768))
    (Hroom : Z.le (Z.add (ds_pending s) 2) PBL)
    (Vdl : and (Z.le 0 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (Z.le (@arr_get Z ddl (@arr_get Z dist_code_a idx)) 15))
    (P11 : @eq (bv 64) (getr regs 11) (zw LT))
    (P15 : @eq (bv 64) (getr regs 15) (zw (Z.add S 5940)))
    (P31 : @eq (bv 64) (getr regs 31) (zw (Z.add S 5936)))
    (P13 : @eq (bv 64) (getr regs 13) (zw (Z.add S 16)))
    (P16 : @eq (bv 64) (getr regs 16) (zw (Z.add S 40)))
    (P17 : @eq (bv 64) (getr regs 17) (zw 2147450880))
    (P2 : @eq (bv 64) (getr regs 2) (zw (Z.sub sp 144)))
    (P12 : @eq (bv 64) (getr regs 12) (zw DT))
    (P5 : @eq (bv 64) (getr regs 5) (zw (Z.add S 5888)))
    (P30 : @eq (bv 64) (getr regs 30) (zw sx))
    (P8 : @eq (bv 64) (getr regs 8) (zw 16))
    (P19 : @eq (bv 64) (getr regs 19) (zw (Z.add S 5900)))
    (P22 : @eq (bv 64) (getr regs 22) (zw (Z.add (Z.div (Z.add S 5888) (Z.pow 2 3)) 2147450880)))
    (P23 : @eq (bv 64) (getr regs 23) (zw (Z.add (Z.div (Z.add S 5940) (Z.pow 2 3)) 2147450880)))
    (P29 : @eq (bv 64) (getr regs 29) (zw (Z.add (Z.div (Z.add S 5900) (Z.pow 2 3)) 2147450880)))
    (P27 : @eq (bv 64) (getr regs 27) (zw d1))
    (P10 : @eq (bv 64) (getr regs 10) (zw idx))
    (P6 : @eq (bv 64) (getr regs 6) (zw AddrAU.d__dist_code))
    (Ppb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (@arr_len Z (ds_pending_buf s)))), and (Z.le 0 (@arr_get Z (ds_pending_buf s) i)) (Z.lt (@arr_get Z (ds_pending_buf s) i) 256))
    (Pbinv : BINV PBL s)
    (Pfc : forall t : tree_id, @eq arr (tree_fc s t) (tree_fc ds t))
    (Pdl : forall t : tree_id, @eq arr (tree_dl s t) (tree_dl ds t))
    (PLB : @eq Z (ds_lit_bufsize s) (ds_lit_bufsize ds))
    (Psn : @eq Z (ds_sym_next s) (ds_sym_next ds))
    (Plen : @eq Z (@arr_len Z (ds_pending_buf s)) PBL)
    (Hbv : and (Z.le 0 (ds_bi_valid s)) (Z.le (ds_bi_valid s) 16))
    (Hbb : and (Z.le 0 (ds_bi_buf s)) (Z.lt (ds_bi_buf s) (Z.pow 2 16)))
    (Hpd : and (Z.le 0 (ds_pending s)) (Z.le (ds_pending s) PBL))
    (HS' : and (Z.le 0 S) (Z.le (Z.add S 5968) (Z.pow 2 63)))
    (HPB' : and (Z.le 0 (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) (Z.pow 2 63)))
    (HD : or (Z.le (Z.add S 5968) (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) S))
    (MS : forall (x : bv 64) (_ : and (Z.le S (@bv_unsigned 64 x)) (Z.lt (@bv_unsigned 64 x) (Z.add S 5968))), not (@eq (option (bv 8)) (m x) (@None (bv 8))))
    (MP : forall (x : bv 64) (_ : and (Z.le (p_pending_buf p) (@bv_unsigned 64 x)) (Z.lt (@bv_unsigned 64 x) (Z.add (p_pending_buf p) PBL))), not (@eq (option (bv 8)) (m x) (@None (bv 8))))
    (Csn : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5900)) 4) (@Some (list (bv 8)) (Z_to_le_bytes 4 (ds_sym_next ds))))
    (Csb : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5888)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (Z.add (p_pending_buf p) (ds_lit_bufsize ds)))))
    (C40 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 40)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (ds_pending s))))
    (C16 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 16)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (p_pending_buf p))))
    (C5936 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5936)) 2) (@Some (list (bv 8)) (Z_to_le_bytes 2 (ds_bi_buf s))))
    (C5940 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5940)) 4) (@Some (list (bv 8)) (Z_to_le_bytes 4 (ds_bi_valid s))))
    (Cpb : cells s6a_segs m (p_pending_buf p) 1 1 PBL (@arr_get Z (ds_pending_buf s)))
    (TL1 : cells s6a_segs m LT 4 2 286 (@arr_get Z lfc))
    (TL2 : cells s6a_segs m (Z.add LT 2) 4 2 286 (@arr_get Z ldl))
    (TD1 : cells s6a_segs m DT 4 2 30 (@arr_get Z dfc))
    (TD2 : cells s6a_segs m (Z.add DT 2) 4 2 30 (@arr_get Z ddl))
    (HLT' : and (Z.le 0 LT) (Z.le (Z.add LT 1144) (Z.pow 2 63)))
    (HDT' : and (Z.le 0 DT) (Z.le (Z.add DT 120) (Z.pow 2 63)))
    (Tlc : cells s6a_segs m AddrAU.d__length_code 1 1 256 (@arr_get Z length_code_a))
    (Tdc : cells s6a_segs m AddrAU.d__dist_code 1 1 512 (@arr_get Z dist_code_a))
    (Txl : cells s6a_segs m AddrAU.d_extra_lbits 4 4 29 (@arr_get Z extra_lbits_a))
    (Tbl : cells s6a_segs m AddrAU.d_base_length 4 4 29 (@arr_get Z base_length_a))
    (Txd : cells s6a_segs m AddrAU.d_extra_dbits 4 4 30 (@arr_get Z extra_dbits_a))
    (Tbd : cells s6a_segs m AddrAU.d_base_dist 4 4 30 (@arr_get Z base_dist_a))
    (SH0 : shz0 s6a_segs m S 5968)
    (SH1 : shz0 s6a_segs m (p_pending_buf p) PBL)
    (SH2 : shz0 s6a_segs m LT 1144)
    (SH3 : shz0 s6a_segs m DT 120)
    (SH4 : shz0 s6a_segs m AddrAU.d__length_code 256)
    (SH5 : shz0 s6a_segs m AddrAU.d__dist_code 512)
    (SH6 : shz0 s6a_segs m AddrAU.d_extra_lbits 112)
    (SH7 : shz0 s6a_segs m AddrAU.d_base_length 112)
    (SH8 : shz0 s6a_segs m AddrAU.d_extra_dbits 120)
    (SH9 : shz0 s6a_segs m AddrAU.d_base_dist 120)
    (SH10 : shz s6a_segs m AddrAU.d_extra_lbits 116)
    (Hdc : and (Z.le 0 (@arr_get Z dist_code_a idx)) (Z.lt (@arr_get Z dist_code_a idx) 30))
    (Edl : @eq Z (pb ddl (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))
    (Vfc : and (Z.le 0 (@arr_get Z dfc (@arr_get Z dist_code_a idx))) (Z.lt (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (Z.pow 2 15)))
    (Efc : @eq Z (pb dfc (@arr_get Z dist_code_a idx)) (@arr_get Z dfc (@arr_get Z dist_code_a idx)))
    (HDTa : Z.lt 0 DT)
    (HDTb : @eq Z (Z.modulo DT 2) 0)
    (HPB0' : Z.lt 0 (p_pending_buf p))
    (BS : and (Z.le 0 S) (Z.le (Z.add S 5968) (Z.pow 2 47)))
    (BP : and (Z.le 0 (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) (Z.pow 2 47)))
    (BD : and (Z.le 0 DT) (Z.le (Z.add DT 120) (Z.pow 2 47)))
    (HSPH' : Z.le (Z.add 17594333495296 144) sp)
    (CF0 : Z.lt (Z.sub 16 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (ds_bi_valid s))
    (CF : Z.lt (Z.sub 16 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (ds_bi_valid s))
    (R : bvmap 5 (bv 64))
    (HR : regs_ok (mkE regs (@app Z (@cons Z S (@cons Z (p_pending_buf p) (@cons Z (ds_pending s) (@cons Z (ds_lit_bufsize ds) (@cons Z (ds_bi_valid s) (@cons Z LT (@cons Z DT (@cons Z 0 (@cons Z d1 (@cons Z sx (@cons Z (ds_sym_next ds) (@cons Z 0 (@cons Z (Z.sub sp 144) (@cons Z 0 (@cons Z idx (@cons Z (ds_bi_buf s) (@nil Z))))))))))))))))) NoVals) (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s)) F0') (@cons expr (EVar 0) (@cons expr (EVar 1) (@cons expr (EVar 44) (@cons expr (EVar 3) (@cons expr (EVar 4) (@cons expr (EAdd (EVar 32) (ELit 5888)) (@cons expr (ELit AddrAU.d_extra_dbits) (@cons expr (EApp1 4 (EApp1 6 (EVar 46))) (@cons expr (ELit 16) (@cons expr (ELit 31) (@cons expr (ELit (-(addr! (AddrAU.d_extra_dbits + 0x1)))) (@cons expr (EVar 37) (@cons expr (EVar 38) (@cons expr (EAdd (EVar 32) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880)) (@cons expr (EAdd (EVar 32) (ELit 5940)) (@cons expr (EAdd (EVar 32) (ELit 40)) (@cons expr (ELit 2147450880) (@cons expr (EVar 33) (@cons expr (EAdd (EVar 32) (ELit 5900)) (@cons expr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) (@cons expr (ELtb (EAdd (EVar 33) (EVar 34)) (ELit 1)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5888)) 3) (ELit 2147450880)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)) (@cons expr (EApp1 6 (EVar 46)) (@cons expr (EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16))) (@cons expr (EShl (EApp1 6 (EVar 46)) 2) (@cons expr (EVar 40) (@cons expr (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5900)) 3) (ELit 2147450880)) (@cons expr (EVar 41) (@cons expr (EAdd (EVar 32) (ELit 5936)) (@nil expr))))))))))))))))))))))))))))))))) R)
    (Hfr : forall (r : bv 5) (_ : @eq bool (reg_in r (@cons (bv 5) 6%bv (@cons (bv 5) 7%bv (@cons (bv 5) 9%bv (@cons (bv 5) 10%bv (@cons (bv 5) 14%bv (@cons (bv 5) 18%bv (@cons (bv 5) 20%bv (@cons (bv 5) 21%bv (@cons (bv 5) 24%bv (@cons (bv 5) 25%bv (@cons (bv 5) 26%bv (@cons (bv 5) 28%bv (@nil (bv 5))))))))))))))) false), @eq (bv 64) (getr R r) (getr regs r))
    (Hinv : inv_ok s6a_segs m (mkE regs (@app Z (@cons Z S (@cons Z (p_pending_buf p) (@cons Z (ds_pending s) (@cons Z (ds_lit_bufsize ds) (@cons Z (ds_bi_valid s) (@cons Z LT (@cons Z DT (@cons Z 0 (@cons Z d1 (@cons Z sx (@cons Z (ds_sym_next ds) (@cons Z 0 (@cons Z (Z.sub sp 144) (@cons Z 0 (@cons Z idx (@cons Z (ds_bi_buf s) (@nil Z))))))))))))))))) NoVals) (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s)) F0') {| s_pc := ELit (addr! (AddrAU.f_compress_block + 0x978)); s_regs := @cons expr (EVar 0) (@cons expr (EVar 1) (@cons expr (EVar 44) (@cons expr (EVar 3) (@cons expr (EVar 4) (@cons expr (EAdd (EVar 32) (ELit 5888)) (@cons expr (ELit AddrAU.d_extra_dbits) (@cons expr (EApp1 4 (EApp1 6 (EVar 46))) (@cons expr (ELit 16) (@cons expr (ELit 31) (@cons expr (ELit (-(addr! (AddrAU.d_extra_dbits + 0x1)))) (@cons expr (EVar 37) (@cons expr (EVar 38) (@cons expr (EAdd (EVar 32) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880)) (@cons expr (EAdd (EVar 32) (ELit 5940)) (@cons expr (EAdd (EVar 32) (ELit 40)) (@cons expr (ELit 2147450880) (@cons expr (EVar 33) (@cons expr (EAdd (EVar 32) (ELit 5900)) (@cons expr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) (@cons expr (ELtb (EAdd (EVar 33) (EVar 34)) (ELit 1)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5888)) 3) (ELit 2147450880)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)) (@cons expr (EApp1 6 (EVar 46)) (@cons expr (EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16))) (@cons expr (EShl (EApp1 6 (EVar 46)) 2) (@cons expr (EVar 40) (@cons expr (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5900)) 3) (ELit 2147450880)) (@cons expr (EVar 41) (@cons expr (EAdd (EVar 32) (ELit 5936)) (@nil expr)))))))))))))))))))))))))))))))); s_log := @cons sentry {| e_s := EVar 32; e_k := 5940; e_w := 4; e_v := EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16)) |} (@cons sentry {| e_s := EVar 32; e_k := 5936; e_w := 2; e_v := EOpqw ALU_SRL (EApp1 3 (EApp1 6 (EVar 46))) (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) |} (@cons sentry {| e_s := EAdd (EVar 33) (EVar 34); e_k := 1; e_w := 1; e_v := EZx 8 (EShr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) 8) |} (@cons sentry {| e_s := EVar 32; e_k := 40; e_w := 8; e_v := EAdd (EVar 34) (ELit 2) |} (@cons sentry {| e_s := EAdd (EVar 33) (EVar 34); e_k := 0; e_w := 1; e_v := EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36)) |} (@cons sentry {| e_s := EVar 32; e_k := 40; e_w := 8; e_v := EAdd (EVar 34) (ELit 1) |} (@cons sentry {| e_s := EVar 32; e_k := 5936; e_w := 2; e_v := EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36)) |} (@nil sentry))))))); s_next := 48; s_vb := @cons (prod nat Z) (@pair nat Z 32%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 33%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 34%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 35%nat 4294967296) (@cons (prod nat Z) (@pair nat Z 36%nat 17) (@cons (prod nat Z) (@pair nat Z 37%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 38%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 39%nat 256) (@cons (prod nat Z) (@pair nat Z 40%nat 32768) (@cons (prod nat Z) (@pair nat Z 41%nat ((AddrAU.f__ZNK6__asan23StackAddressDescription5PrintEv + 0x380) / 2 ^ 3 + 2147450880)) (@cons (prod nat Z) (@pair nat Z 42%nat ((AddrAU.f__ZNK6__asan23StackAddressDescription5PrintEv + 0x398) / 2 ^ 3 + 2147450880)) (@cons (prod nat Z) (@pair nat Z 43%nat 30) (@cons (prod nat Z) (@pair nat Z 44%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 45%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 46%nat 512) (@cons (prod nat Z) (@pair nat Z 47%nat 65536) (@cons (prod nat Z) (@pair nat Z 48%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 49%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 50%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 51%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 52%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 53%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 54%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 55%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 56%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 57%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 58%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 0%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 1%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 2%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 3%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 4%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 5%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 6%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 7%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 8%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 9%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 10%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 11%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 12%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 13%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 14%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 15%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 16%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 17%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 18%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 19%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 20%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 21%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 22%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 23%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 24%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 25%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 26%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 27%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 28%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 29%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 30%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 31%nat 18446744073709551616) (@nil (prod nat Z)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))); s_flat := @cons region {| r_s := EShr (EAdd (EVar 46) (ELit AddrAU.d__dist_code)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 46; r_lo := AddrAU.d__dist_code; r_hi := (addr! (AddrAU.d__dist_code + 0x1)) |} (@cons region {| r_s := EShr (EAdd (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) (ELit 2)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2); r_lo := 0; r_hi := 4 |} (@cons region {| r_s := EShr (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 33) (EVar 34)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |} (@cons region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 32; r_lo := 5936; r_hi := 5938 |} (@cons region {| r_s := EVar 32; r_lo := 40; r_hi := 48 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 1 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 1; r_hi := 2 |} (@cons region {| r_s := EVar 32; r_lo := 5940; r_hi := 5944 |} (@nil region)))))))))))))))))); s_dj := @cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 33) (EVar 34)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@nil (prod region region))))))))))))); s_sok := @cons region {| r_s := EVar 32; r_lo := 5936; r_hi := 5938 |} (@cons region {| r_s := EVar 32; r_lo := 40; r_hi := 48 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 1 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 1; r_hi := 2 |} (@cons region {| r_s := EVar 32; r_lo := 5940; r_hi := 5944 |} (@nil region))))); s_rd := @cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 33) (EVar 34)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 16) 8%nat) (EVar 33)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 40) 8%nat) (EVar 34)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 40)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 16)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 5936) 2%nat) (EVar 47)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 5936)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 0) 2%nat) (EApp1 3 (EApp1 6 (EVar 46)))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 5940) 4%nat) (EVar 36)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 2) 2%nat) (EApp1 4 (EApp1 6 (EVar 46)))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 5940)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) (ELit 2)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 46) AddrAU.d__dist_code) 1%nat) (EApp1 6 (EVar 46))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 46) (ELit AddrAU.d__dist_code)) 3) 2147450880) 1%nat) (ELit 0)) (@nil (prod (prod (prod expr Z) nat) expr))))))))))))))))) |})
    (Hms : mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_compress_block + 0x77c)) m s6a_rom) (@mkst fx R (waddr! (AddrAU.f_compress_block + 0x978)) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m (zw (Z.add S 5936)) (Z_to_le_bytes 2 (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))))) (zw (Z.add S 40)) (Z_to_le_bytes 8 (Z.add (ds_pending s) 1))) (zw (Z.add (p_pending_buf p) (ds_pending s))) (Z_to_le_bytes 1 (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))))) (zw (Z.add S 40)) (Z_to_le_bytes 8 (Z.add (ds_pending s) 2))) (zw (Z.add (Z.add (p_pending_buf p) (ds_pending s)) 1)) (Z_to_le_bytes 1 (Z.modulo (Z.div (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))) (Z.pow 2 8)) (Z.pow 2 8)))) (zw (Z.add S 5936)) (Z_to_le_bytes 2 (zaluw ALU_SRL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (Z.add (Z.sub 0 (ds_bi_valid s)) 16)))) (zw (Z.add S 5940)) (Z_to_le_bytes 4 (Z.add (Z.add (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 4 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s)) (-16)))) s6a_rom)),
  @ex (bvmap 5 (bv 64)) (fun R0 : bvmap 5 (bv 64) => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => and (mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_compress_block + 0x77c)) m s6a_rom) (@mkst fx R0 (waddr! (AddrAU.f_compress_block + 0x978)) m' s6a_rom)) (and (CompressBlk6a_1.CI F mem0 S p PBL ds m0 m' (send_bits s (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))) (and (CompressBlk6a_1.KREGSA S sp LT DT R0 sx) (and (@eq (bv 64) (getr R0 27) (zw d1)) (and (@eq (bv 64) (getr R0 24) (zw (@arr_get Z dist_code_a idx))) (and (@eq (bv 64) (getr R0 26) (zw (Z.mul (@arr_get Z dist_code_a idx) 4))) (and (@eq (bv 64) (getr R0 25) (zw (ds_bi_valid (send_bits s (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))))) (and (@eq (bv 64) (getr R0 6) (zw AddrAU.d_extra_dbits)) (and (@eq (bv 64) (getr R0 10) (zw (Z.lxor AddrAU.d_extra_dbits (-1)))) (forall (r : bv 5) (_ : @eq bool (reg_in r CompressBlk6a_1.CLOBI) false), @eq (bv 64) (getr R0 r) (getr regs r)))))))))))).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 HB HRC HP HAG HAG0 Hidx Hsx Hd1 Hroom Vdl P11 P15 P31 P13 P16 P17 P2 P12 P5 P30 P8 P19 P22 P23 P29 P27 P10 P6 Ppb Pbinv Pfc Pdl PLB Psn Plen Hbv Hbb Hpd HS' HPB' HD MS MP Csn Csb C40 C16 C5936 C5940 Cpb TL1 TL2 TD1 TD2 HLT' HDT' Tlc Tdc Txl Tbl Txd Tbd SH0 SH1 SH2 SH3 SH4 SH5 SH6 SH7 SH8 SH9 SH10 Hdc Edl Vfc Efc HDTa HDTb HPB0' BS BP BD HSPH' CF0 CF R HR Hfr Hinv Hms.
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_flush (25%bv : reg) HR nf|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr).
Qed.

Lemma dcode_siteA_h_flush : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) HAG0 Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P27 P10 P6.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HADT) as BD.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  intros CF0.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open 160%nat [false; false; false; false; false; false; false; false; false; false; false; false; false;
        false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true;
        false]
            [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (ELit 0); RVal (EVar 36); RVal (EApp1 3 (EApp1 6 (EVar 46)));
             RVal (ELit 0); RVal (EVar 47); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33);
             RVal (ELit 0); RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(27, EVar 40); (10, EVar 46); (6, ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 38: (try symexF_acc; scm). 37: (try symexF_acc; scm). 36: (try symexF_acc; scm).
    35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm).
    31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm).
    27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm).
    23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
    19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc.
    58: (L1SymSplitE1.l1sx_go; scm). 57: (L1SymSplitE1.l1sx_go; scm). 56: (L1SymSplitE1.l1sx_go; scm).
    55: (L1SymSplitE1.l1sx_go; scm). 54: (L1SymSplitE1.l1sx_go; scm). 53: (L1SymSplitE1.l1sx_go; scm).
    52: (L1SymSplitE1.l1sx_go; scm). 51: (L1SymSplitE1.l1sx_go; scm). 50: (L1SymSplitE1.l1sx_go; scm).
    49: (L1SymSplitE1.l1sx_go; scm). 48: (L1SymSplitE1.l1sx_go; scm). 47: (L1SymSplitE1.l1sx_go; scm).
    46: (L1SymSplitE1.l1sx_go; scm). 45: (L1SymSplitE1.l1sx_go; scm). 44: (L1SymSplitE1.l1sx_go; scm).
    43: (L1SymSplitE1.l1sx_go; scm). 42: (L1SymSplitE1.l1sx_go; scm). 41: (L1SymSplitE1.l1sx_go; scm).
    40: (L1SymSplitE1.l1sx_go; scm). 39: (L1SymSplitE1.l1sx_go; scm). 38: (L1SymSplitE1.l1sx_go; scm).
    37: (L1SymSplitE1.l1sx_go; scm). 36: (L1SymSplitE1.l1sx_go; scm). 35: (L1SymSplitE1.l1sx_go; scm).
    34: (L1SymSplitE1.l1sx_go; scm). 33: (L1SymSplitE1.l1sx_go; scm). 32: (L1SymSplitE1.l1sx_go; scm).
    31: (L1SymSplitE1.l1sx_go; scm). 30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm).
    28: (L1SymSplitE1.l1sx_go; scm). 27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm).
    25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm).
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm).
    1: (L1SymSplitE1.l1sx_go; scm).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exact (dcode_siteA_h_flush_fin regs m0 m s sx idx d1 HB HRC HP HAG HAG0 Hidx Hsx Hd1 Hroom Vdl P11 P15 P31 P13 P16 P17 P2 P12 P5 P30 P8 P19 P22 P23 P29 P27 P10 P6 Ppb Pbinv Pfc Pdl PLB Psn Plen Hbv Hbb Hpd HS' HPB' HD MS MP Csn Csb C40 C16 C5936 C5940 Cpb TL1 TL2 TD1 TD2 HLT' HDT' Tlc Tdc Txl Tbl Txd Tbd SH0 SH1 SH2 SH3 SH4 SH5 SH6 SH7 SH8 SH9 SH10 Hdc Edl Vfc Efc HDTa HDTb HPB0' BS BP BD HSPH' CF0 CF R HR Hfr Hinv Hms).
  - exfalso; lia.
Qed.

(*                case cut (                   ): case 2 of dcode_siteA_h (its `destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a ` sentence) as a Section lemma: the
   same statement with the case premise added; the parent's prefix and this case word for word; proof only. *)
Lemma dcode_siteA_h_keep : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s <= 16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) HAG0 Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P27 P10 P6.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HADT) as BD.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  intros CF0.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - exfalso; lia.
  - run_open 160%nat [false; false; false; false; false; false; false; false; true; false; false; false]
            [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (ELit 0); RVal (EVar 36); RVal (EApp1 3 (EApp1 6 (EVar 46)));
             RVal (ELit 0); RVal (EVar 47)]
        (CompressBlk6a_1.KPA ++ [(27, EVar 40); (10, EVar 46); (6, ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: L1SymSplitE1.l1sx_cut_sc. 23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm).
    21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm).
    18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm).
    15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_keep (25%bv : reg) HR nf|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr).
Qed.

Lemma dcode_siteA_h : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  (*                case cut: the two cases are dcode_siteA_h_flush / dcode_siteA_h_keep *)
  intros regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 dc Hroom Vdl HK P27 P10 P6 s2.
  destruct (Z_lt_le_dec (16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s)) as [C|C]; [exact (dcode_siteA_h_flush regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 Hroom Vdl HK P27 P10 P6 C) | exact (dcode_siteA_h_keep regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 Hroom Vdl HK P27 P10 P6 C)].
Qed.

End Walk.
End FXG.
