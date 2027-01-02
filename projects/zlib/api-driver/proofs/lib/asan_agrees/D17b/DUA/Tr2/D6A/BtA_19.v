(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 c6303eae05f970226ecbc56cd89df5aa *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 19: gen_codes' loop (+0x187c ..
   +0x1928; U's BuildTree6u_10 h_blk / r_blk / w_blk): for n = 0 .. max_code, a code of length len takes
   next_code[len]++ (in the frame) and its bi_reverse; and the whole of gen_codes against GenCodesModel. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BtA_19 () := KReplay.lz_vm "#$s%C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z00C?!t:T4D17b3DUA3Tr23D6A6BtA_193FXG4Walk2GC3GI9C;!t%a7ShadowA4shz0C<!tvfSegs6a8s6a_segsC9!szT2E18DSLayout8dsl_SIZEC>!vbu5WREGS!yB25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!{y>Z01!s`>t!s`@2!wKh!u_$83CIN!{Nf>BuildTreeM!{]$bt_upd!vU82eq!|io7arr_len!sxf9!u6+5tsize!w,oNSH!suoFBM!tlpCX!wXrget!xl:x00I!~OU4LibA5ExecF7mstepsF00C8!u&UPropExec4mkstK!#8uC!#:2,!u<-4True01!#5cm7s6a_rom!#:4;4bool!#3u=3eqb!x2rset!sxm6wrap16!ztn5HREGS!v/=add!#9PX9SymEx2Tac6reg_in!#9Ov6CLOBG9K!x^A2!{I`getr!uyY6MemRel6mapped!w&=div!sC=pow!x]n<shz_keep_cinC!}L75proj1!#@}c!#?<$A8amem_rng!u:g5!u:$3apz!#@{a=p_pending_buf!xK`;sub_frange!#BaV!#78,3rng!wX=2!y8<6modulo!u<Y7BitsLib2BR!whg;TreesRodA6a@trees_rod_clearA!w-`9!s7$_out!{tn2GC!}/=sub!zsm:BT_FRAME6a!woa3BRH!#>R8or00!t&a6BR!w#$!|ka;dsl_scalar!#K[b:dsl_arrays!#Epo9tree_len!toc9dsl_pendA!}p83notK!#S$B2!tRY<!#JK'Lib9BRT_cells!|s`5!si%!w1o4toff!uz<3nat!#W3-!sE71!uI`4cell!w$f7dsc_off!~qg:TreesApi6a:call_frameC4!#48%9micromega9SatDivModCZ_mod_nonneg!s,&I!#G{<0!#AH<list01I!t;5:ZM!s1';!#5b$!uU$!#[&=!sr%0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr!wF8!sI22!sIE1!tbD3Op203K!vaA1!wH<8B!uJ&C!zW@CZ!sT$Checker_sound!#Pj72eq!#Q+3!#J521!t:A=!t:0C!zg<4find!{L@!wmF4!y/F5!sJF!x]F7!#`pwHRSd!#Ez<3mul!#9MU!tE&6U=!#71'6u_19toff_mod4!szm;elems_range!#;Ge<DeflateState8sd_!t,$!t}ntsize!s|&!#^QoF!x3<7div_mo!#R#<=mod_pos_boun!sMBneg!sM25!zk$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#;<A!#5?6!#;<:2!#5HC5Psatz!#7y7!sO8!sxL5!sOK7!uFN1!s{K4!#3H=3Pol!#sg>1Z!#4/7!#8x5!#4zF7!sqI!#6\E5!#Aa75False00!#OLmshadow_apz!#6cv2RB!#FHX:!#_r$Expr2z!#\=n3GCB!~F<8eqb_spec!#B7;7reflect!#F--5Lists7ListDef6Forall02I!#I{X!uo%8sidecond!#S$Z!sn+c_deno!#S%Y!#dA+3mkEC!#Ld;app!t/c6NoVal!#9gm3stF!uldF0'K!x6i5K!{oc4expr0:!snj3!snj2!snj9!snj1!wvj1K!$/'?5Instr;branch_!sX%!#4Uf9!$&T$Sym6sh0_rd!#lx^3rdn!#6~ded!#[XC1!$2P:?!s<26BvBase=bytes_le_to_Z!#6IB1!#5Y_9scs!#5Zh=!t^%_of_rev!#O+73a!xw$!sA78eq_ind_rC3!#yt$7tactics<f_equal_hel!#6Ec7pins_ok!#Uq<prod!#|zW!||7!#ZU=!t6$!v%-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#=e;;le_preorder!v-<:comparison!uD>!sL/2!|aevv!xVc8vb_goals!uO<3nat!$0@g;LmatchModel8pb!#Q$%!u6X7TreeMem8hv!#Qok!tm0wb!#Rox=sd_extra_bit!#@3m8stree_dl!yjd3vf1!ykdf!yk&!#44crg!so$!#G&_6regi!}L$!slg!$;~<>pow_pos!#hs%!sN<:pow!sJ'!#O#4!#ip/div!#ip0!#:`_7flat_ok!#HN<snd!t0`6sok!t/@fst!#Y\<add_0_r!#>BJ>Riscv!sE+8store_ok!#~n<to_na!#=Uc>symex_!t=+!x25;Zify!#:5+w_iff_rev!#T;2Peano2le!#kg7!sk/5mkrel!uO=of!uO$!sF24Znat5Nat2Z6inj_leC!$9g?;bv_unsigned!t_B7!uL&!sMB9and_morph!sOB6eq!su%!#A#6!v\%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!wXE!#Qce8!#56%!$/ga6acc_in!ska<rng_acc_litZ!#=,Y!uO%F7accs_ok!sla8run_accs!#\@v4btCw!x,c;entry_state!#5J;6length!v&a<symexF!#rV%!#7I^9sym!u$%01!#<E`s!ut$!#<Eb!sl&!tZa!uK-!#]~`3run!$Xx=N00!#6A@5bv_eq!#=<`reg!|K]!vu+_r!$X%[!#B^,change!$FGc7sr_pi!$3;Z!uJ&5sr_i!#@-ainv!vyc4s_pc!sh`9mem!#VH^!v-+_log!#ZvU7CatExec6wbytes!#YjRZ_to_le_!sc&!#=H56!#WI$!|9A4BvW!$DpY!$3f/6BRT_fc!$%C9x!#_5h!$B}-C!$B}2_w!$LUY7RomRead<wr_ok_!wU&!sq`:!sq%refl!y0^D!#:R$_!xY1!zkY!$9D$@!s7$_out!u]`!st'!$JZ,_here!ubWStoreOk<!t^%_grows!$Vol;!$aO%_set!ubacell_write_other!#AEv:NCX!t+%A!#bS;tra!#7ha6sr_ge!#N?c:!$Xe$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation LOC3 := (BtA_3.LOC3 S sa t).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation xbits := (GenBitlenModel.xbits t).
Local Abbreviation GBASE := (BtA_12.GBASE S sa t).
Local Abbreviation GLR := (BtA_12.GLR S sa t).
Local Abbreviation GLL := (BtA_12.GLL S sa t).
Local Abbreviation GLB := (BtA_12.GLB S sa t).
Local Abbreviation GLX := (BtA_12.GLX S sa t).
(* bl_count[bits] + 1 through lh's sign extension (U's BuildTree6u_7 wrap16_sx_addk) *)
Lemma wrap16_sx_addkA : forall a k, wrap16 (szwrap 16 a + k) = wrap16 (a + k).
Proof using S sa.
  intros a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

(* bl_count[i] (the read hook knows the trees' 4-byte strides only) *)
Lemma bc_readA : forall m BC i a, cells s6a_segs m (S + 2976) 2 2 16 (arr_get BC) -> 0 <= i < 16 ->
  0 <= arr_get BC i < 65536 -> a = S + i * 2 ^ 1 + 2976 ->
  exists bs, rdn s6a_segs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb BC i.
Proof.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  replace (S + i * 2 ^ 1 + 2976) with (S + 2976 + 2 * i) by lia.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.

(* BtA_12's facts on t, restated here: their closed forms carry the walk's variables *)
Lemma shrd_k : forall m a x k, cell s6a_segs m (shadow_of x) 1 k -> 0 <= k < 8 -> a = x / 2 ^ 3 + 2147450880 ->
  exists bs, rdn s6a_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros m a x k Hc Hk ->. rewrite <- shadow_of_div. exists (Z_to_le_bytes 1 k). split; [exact Hc|].
  rewrite bytes_le_to_Z_of_Z. apply Z.mod_small. cbn. lia.
Qed.
Lemma ml_rangeA : 7 <= ML <= 15.
Proof. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.
Lemma base_rangeA : 0 <= BASE < 300 /\ BASE < E.
Proof. pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia. Qed.
Lemma xbits_rangeA : forall n, 0 <= xbits n < 16.
Proof.
  intros n. unfold GenBitlenModel.xbits. destruct (BASE <=? n); [|lia].
  pose proof (extra_lbits_bound (n - BASE)). pose proof (extra_dbits_bound (n - BASE)).
  pose proof (extra_blbits_bound (n - BASE)).
  destruct t; cbn [sd_extra_bits]; lia.
Qed.
Lemma EXP_rangeA : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= AddrA.d_extra_blbits + 0x4c /\ EXP R6a t mod 8 = 0.
Proof.
  clear - t. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES;
    repeat split; try lia; reflexivity.
Qed.
Lemma extra_readA : forall m i a, trees_rod_clearA m -> 0 <= i < E - BASE -> a = EXP R6a t + i * 2 ^ 2 ->
  exists bs, rdn s6a_segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = arr_get (sd_extra_bits t) i mod 2 ^ 32.
Proof.
  intros m i a HRC Hi ->.
  destruct t; cbn [TreesRod.EXP sd_extra_bits sd_elems sd_extra_base] in *;
    unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES in *.
  - pose proof (extra_lbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_lbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
  - pose proof (extra_dbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_dbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
  - pose proof (extra_blbits_bound i). rewrite Z.mod_small by lia.
    apply (extra_blbits_readA s6a_segs m trodA_ok6a HRC i); cbn; lia.
Qed.

Lemma LOCG_keep3 : forall m1 m Fv FBa mc, agree_out GB m1 m -> LOCG m1 Fv FBa mc -> LOCG m Fv FBa mc.
Proof. exact (BtA_10.LOCG_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.

Local Ltac gregs HR Hfr := unfold BtA_12.GLX, BtA_12.GLB, BtA_12.GLL, BtA_12.GLR, BtA_12.GBASE; bt_regs_of HR Hfr.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.

(* the side goals over a view of the state (stF): separations, a shadow address's bounds, footprint accesses,
   bl_count's reads *)
Local Ltac vclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf;
            first [ eapply bc_readA;
                    [ eassumption | lia
                    | first [ lia | match goal with H : forall i, 0 <= i < 16 -> _ |- _ => apply H; lia end ]
                    | lia ]
                  | bt_vfix; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.


Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation CIN := (BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation HREGS := (BtA_18.HREGS S sa t).
Local Abbreviation GCB := (BtA_18.GCB S sa t).
Local Abbreviation NCX := BtA_18.NCX.
Local Abbreviation NSH := BtA_18.NSH.
Local Abbreviation FBM := BtA_18.FBM.

(* next_code[l] written (U's NCX_write) *)
Lemma NCX_writeA : forall m FBa nc l v b v',
  NCX m FBa nc -> arr_len nc = 16 -> (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536) ->
  0 <= FBa -> FBa + 96 <= 2 ^ 64 ->
  1 <= l <= 15 -> b = FBa + 32 + 2 * l -> Z_to_le_bytes 2 v' = Z_to_le_bytes 2 v ->
  NCX (wbytes m (zw b) (Z_to_le_bytes 2 v')) FBa (arr_set nc l (wrap16 v))
  /\ arr_len (arr_set nc l (wrap16 v)) = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get (arr_set nc l (wrap16 v)) i < 65536).
Proof.
  intros m FBa nc l v b v' Hnc Lnc Rnc H0 H1 Hl -> Ev. split; [|split].
  - intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite Lnc.
    destruct (Z.eq_dec l j) as [<-|Hne].
    + replace ((0 <=? l) && (l <? 16)) with true
        by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Z.eqb_refl, Ev.
      rewrite <- (SymExec.Z_to_le_bytes_mod 2 v). change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite <- wrap16_mod.
      apply cell_write_same; cbn; lia.
    + replace (l =? j) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact (Hnc j Hj).
  - rewrite arr_len_set. exact Lnc.
  - intros j Hj. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range' | exact (Rnc j Hj)].
Qed.

(* next_code across a store outside it *)
Lemma NCX_otherA : forall m FBa nc (b : Z) bs,
  NCX m FBa nc -> 0 <= FBa -> FBa + 96 <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (FBa + 64 <= b \/ b + Z.of_nat (length bs) <= FBa + 34) ->
  NCX (wbytes m (zw b) bs) FBa nc.
Proof. intros m FBa nc b bs Hnc H0 H1 Hb Hbn Hd j Hj. apply cell_write_other; try (cbn; lia). exact (Hnc j Hj). Qed.

(* the loop's registers in an iteration's middle: n, &tree[n] *)
Definition RB (R : bvmap 5 word) (FBa mc n : Z) : Prop :=
  GCB R FBa mc /\ getr R 12 = zw n /\ getr R 10 = zw (T + 4 * n).
(* the bi_reverse loop's head, +0x18cc: len + 1 counting down, the code shifted so far, the result so far *)
Definition RREGS (R : bvmap 5 word) (FBa mc n len code res : Z) : Prop :=
  RB R FBa mc n /\ getr R 11 = zw (len + 1) /\ getr R 15 = zw code /\ getr R 16 = zw res.
(* after it, +0x18e4: the reversed code *)
Definition WREGS (R : bvmap 5 word) (FBa mc n v : Z) : Prop := RB R FBa mc n /\ getr R 17 = zw v.

Local Ltac wregs HR Hfr := unfold WREGS, RREGS, RB, BtA_18.HREGS, BtA_18.GCB; bt_regs_of HR Hfr.

(* EVar 32 S, 33 T, 34 sa, 35 the frame, 36 max_code, 37 n, 38 len, 39 code, 40 res *)
Definition VBw : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 600); (37%nat, 600);
   (38%nat, 16); (39%nat, 65536); (40%nat, 65536)].
Definition GCBP : list (Z * expr) :=
  [(7, EAdd (EVar 35) (ELit 32)); (6, EAdd (EShr (EVar 35) 3) (ELit 2147450880)); (13, EAdd (EVar 36) (ELit 1));
   (14, ELit 1); (18, EVar 33); (26, ELit 2147450880); (9, EVar 34); (27, EVar 35)].
Definition HP9 : list (Z * expr) := GCBP ++ [(12, EVar 37)].
Definition RP9 : list (Z * expr) :=
  GCBP ++ [(12, EVar 37); (10, EAdd (EVar 33) (EShl (EVar 37) 2)); (11, EAdd (EVar 38) (ELit 1)); (15, EVar 39);
           (16, EVar 40)].
Definition WP9 : list (Z * expr) := GCBP ++ [(12, EVar 37); (10, EAdd (EVar 33) (EShl (EVar 37) 2)); (17, EVar 40)].

Definition CHD : Z := (addr! (AddrA.f_build_tree + 0x187c)).
Definition CRV : Z := (addr! (AddrA.f_build_tree + 0x18cc)).
Definition CWR : Z := (addr! (AddrA.f_build_tree + 0x18e4)).
Definition CEX : Z := (addr! (AddrA.f_build_tree + 0x1928)).
Definition btCw : cfg := CFG FB [] [EVar 1%nat] [CHD; CRV; CWR; CEX] [].
Definition CLOBG9 : list reg := [5; 10; 11; 12; 15; 16; 17]%bv.

Section GC.
Variables (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (FBa mc : Z).
Local Abbreviation WI a := (U a DL HP HL HM DP BC OL SL MC).
Hypothesis Hmc : 0 <= mc < E.
Hypothesis RDL : forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536.
Hypothesis LDL : arr_len DL = tsize t.
Hypothesis Hlen : forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15.
Hypothesis HFB0 : FBF FBa.

(* the loop's invariant *)
Definition GI9 (m1 m : word -> option byte) (a nc : arr) : Prop :=
  CIN FBa m1 m (WI a) /\ arr_len a = tsize t /\ NSH m FBa /\ FBM m FBa
  /\ (NCX m FBa nc /\ arr_len nc = 16 /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536)).

(* open the invariant, as the walk's open_ci *)
Local Ltac open_gi HC HZ :=
  let HSZ := fresh "HSZ" in
  pose proof (BtA_18.shz_keep_cin F mem0 mem S p PBL ds ra sp sa RNG HH _ _ FBa _
                (proj1 (proj2 (proj2 HFB0))) HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac open_fb :=
  let H32 := fresh "H32" in let Himg := fresh "Himg" in let HAFB := fresh "HAFB" in
  let Ap1 := fresh "Ap1" in let Ap2 := fresh "Ap2" in let Ap3 := fresh "Ap3" in let Ap4 := fresh "Ap4" in
  let Ap5 := fresh "Ap5" in let HFB := fresh "HFB" in let HFBs := fresh "HFBs" in let RFB := fresh "RFB" in
  let RFBs := fresh "RFBs" in
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs);
  let BFB := fresh "BFB" in
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia);
  let BFBd := fresh "BFBd" in
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia);
  let AW := fresh "AP_FbW" in
  assert (AW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF | lia | lia]);
  let AF := fresh "AP_FbF" in
  assert (AF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]);
  let AS := fresh "AP_FbS" in
  assert (AS : apz (SHF FBa) 12 S 5968)
    by (apply (shadow_apz FBa 96 S 5968 12); [exact HAFB | exact HAS | lia | lia]).

Local Ltac oth_g HFf HFB HFBs :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | bt_apz_lia | unfold dsl_SIZE; bt_apz_lia
        | eapply sub_franges_mono; [exact HFf | lia | lia]
        | eapply sub_franges_mono; [exact HFB | lia | lia]
        | eapply sub_franges_mono; [exact HFBs | lia | lia] ].

(* a cell past this phase's stores, or under its last one *)
Local Ltac cell_c :=
  repeat (first [ apply cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); try assumption.

(* the end of a block under gen_codes' invariant: the run, then GI9's CIN; GI9's rest and the registers are left *)
Local Ltac gfin Hms HB HRC HAG MS MP MF MFB MFS HFf HFB HFBs ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(oth_g HFf HFB HFBs);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ apply (trees_rod_clearA_wr _ _ HRC);
                                     repeat (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
                                     apply wr_ok_refl
                                   | split; [ unfold BtA_18.GC;
                                              repeat (apply agree_out_wbytes;
                                                      [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                                        | rewrite ?length_Z_to_le_bytes;
                                                          first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                                                                | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
                                              exact HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] | ] | ]
      end
  end.

(* ---------------- the head, +0x187c: len = tree[n].Len; for len <> 0, code = next_code[len]++ ---------------- *)
Lemma c_hA : forall regs m1 m a nc n,
  GI9 m1 m a nc -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n <= mc -> HREGS regs FBa mc n ->
  let len := arr_get DL n in
  if len =? 0 then
    exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x187c)) : word) m s6a_rom)
                (mkst R (if n =? mc then ((waddr! (AddrA.f_build_tree + 0x1928)) : word)
                         else ((waddr! (AddrA.f_build_tree + 0x187c)) : word)) m s6a_rom)
      /\ HREGS R FBa mc (n + 1)
      /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r)
  else
    exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x187c)) : word) m s6a_rom)
                   (mkst R ((waddr! (AddrA.f_build_tree + 0x18cc)) : word) m' s6a_rom)
      /\ GI9 m1 m' a (arr_set nc len (wrap16 (arr_get nc len + 1)))
      /\ RREGS R FBa mc n len (arr_get nc len) 0
      /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m a nc n HG HZ Hn HR0. pose proof HG as (HC & La & HNS & (MFB & MFS) & (HNC & Lnc & Rnc)).
  open_gi HC HZ. open_fb.
  pose proof HR0 as ((P7 & P6 & P13 & P14 & P18 & P26 & P9 & P27) & P12).
  assert (Vn : pb DL n = arr_get DL n)
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  pose proof (Hlen n Hn) as Ln. cbv zeta.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct (Z.eqb_spec n mc) as [C2|C2].
    + subst n. run btCw VBw 30%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 1 (EVar 37))] HP9
          [S; T; sa; FBa; mc; mc; 0; 0; 0] a DL HP DP BC.
      all: try vclose.
      bt_blk_nomem Hms ltac:(split; [wregs HR Hfr | bt_fr_weak Hfr]).
    + run btCw VBw 30%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 1 (EVar 37))] HP9
          [S; T; sa; FBa; mc; n; 0; 0; 0] a DL HP DP BC.
      all: try vclose.
      bt_blk_nomem Hms ltac:(split; [wregs HR Hfr | bt_fr_weak Hfr]).
  - set (len := arr_get DL n) in *.
    pose proof (Rnc len ltac:(lia)) as Rl.
    run btCw VBw 40%nat [false; false; false]
        [RVal (ELit 0); RVal (EApp1 1 (EVar 37)); RVal (ELit 0); RVal (EVar 39)] HP9
        [S; T; sa; FBa; mc; n; len; arr_get nc len; 0] a DL HP DP BC.
    all: try vclose.
    all: try (eapply (BtA_18.nsh_read _ FBa (FBa + 32 + 2 * len)); [exact HNS | exact H32 | lia | lia |
                bt_nf; bt_vfix; f_equal; f_equal; lia]).
    all: try (lazymatch goal with |- exists bs, rdn _ _ (zw ?A) 2 = Some bs /\ _ =>
                replace A with (FBa + 32 + 2 * len) by (bt_nf; bt_vfix; lia);
                eapply cell_read_at; [apply HNC; lia | rewrite Z.mod_small; [reflexivity | cbn; lia]] end).
    nf_in Hms. rewrite ?Vn in Hms.
    gfin Hms HB HRC HAG MS MP MF MFB MFS HFf HFB HFBs [KOther].
    + split; [exact La|].
      split; [unfold BtA_18.NSH in *; destruct HNS as (N4 & N5 & N6 & N7); repeat split; cell_c|].
      split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
      apply NCX_writeA; [exact HNC | exact Lnc | exact Rnc | lia | lia | lia | cbn; lia |].
      apply Z_to_le_bytes_eqm. bt_nf; bt_vfix. f_equal; lia.
    + split; [wregs HR Hfr|].
      bt_fr_weak Hfr.
Qed.

(* ---------------- one bi_reverse step, +0x18cc ---------------- *)
Lemma c_rA : forall regs m n len code res,
  RREGS regs FBa mc n len code res -> 0 <= n <= mc -> 1 <= len <= 15 -> 0 <= code < 65536 -> 0 <= res < 65536 ->
  let v := Z.lor (code mod 2 ^ 1) res in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x18cc)) : word) m s6a_rom)
              (mkst R (if len =? 1 then ((waddr! (AddrA.f_build_tree + 0x18e4)) : word)
                       else ((waddr! (AddrA.f_build_tree + 0x18cc)) : word)) m s6a_rom)
    /\ (if len =? 1 then WREGS R FBa mc n v else RREGS R FBa mc n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1))
    /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r).
Proof.
  intros regs m n len code res HRg Hn Hl Hc Hr. cbv zeta.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'. pose proof Htt as Htt'. pose proof elems_range as He.
  pose proof HFB0 as (H32 & Himg & HAFB & _). pose proof HAFB as HAFB'. unfold amem_rng, SHB, HIGHMEM_LO in HAFB'.
  pose proof HRg as (((P7 & P6 & P13 & P14 & P18 & P26 & P9 & P27) & P12 & P10) & P11 & P15 & P16).
  assert (Hc2 : 0 <= code / 2 ^ 1 < 65536) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - subst len. bt_run btCw VBw 20%nat [false] (@nil (option expr)) RP9 [S; T; sa; FBa; mc; n; 1; code; res]
        (stF (arr_make 1 0) DL HP DP BC) RNG.
    bt_blk_nomem Hms ltac:(split; [wregs HR Hfr | bt_fr_weak Hfr]).
    all: try (rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia]).
  - bt_run btCw VBw 20%nat [true] (@nil (option expr)) RP9 [S; T; sa; FBa; mc; n; len; code; res]
        (stF (arr_make 1 0) DL HP DP BC) RNG.
    bt_blk_nomem Hms ltac:(split; [wregs HR Hfr | bt_fr_weak Hfr]).
    all: try (rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia]).
    all: try (f_equal; rewrite ?Z.mod_small by lia; rewrite ?(szwrap_small 32) by lia; lia).
Qed.

(* ---------------- the code's store, +0x18e4: tree[n].Code = v, n++, the loop's test ---------------- *)
Lemma c_wA : forall regs m1 m a nc n v,
  GI9 m1 m a nc -> shz0 s6a_segs m1 S dsl_SIZE -> WREGS regs FBa mc n v -> 0 <= n <= mc -> 0 <= v < 65536 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x18e4)) : word) m s6a_rom)
                 (mkst R (if n =? mc then ((waddr! (AddrA.f_build_tree + 0x1928)) : word)
                          else ((waddr! (AddrA.f_build_tree + 0x187c)) : word)) m' s6a_rom)
    /\ GI9 m1 m' (arr_set a n (wrap16 v)) nc
    /\ HREGS R FBa mc (n + 1)
    /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BtA_19 ()) [] "#7^]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1Cg005<S1DQ1Dg005ZS1Ef5f4f3f2O4g0075S1Fg008BS1Gf6p,1Sg009VS1H!sF$:^S1If8p,3FBap,2mc!sa$5g00<8S1Jg00<SS1Kg00<oS1Lf4O2S1MQ1Kf4!sU$O2O2Q1JQ1Mg00=MS1Nf4g00=iS1O!v17!s%/;!uW%PO1!s$'S1Q!s/'RO1S1SO2O2f4Q1Ef:f9f8f7O4Q!td$>GS1Tp,1Fp,4mem0p,1Sp,1pp,3PBLp,2sp!uK%f;f:g00?VS1Up,2dsp,1tf9p,2DLp,2HPp,2H!s0$Mp,2DPp,2BCp,2OLp,2SLp,2MCO<O:!tE%@oS1V!w3%AIS1WQ1Df9O2g00B[S1Xp,1tO1O3!sS%CnS1Yf:!tV%!vE$g00E=S1Z!s;3FLS1[!s;'f8!sg$Q!t7$Q!t2%8O2Q1OQ!yW%\O3!s@$JQ1K!s<$3O1f0O2Q1Kf0!s7$1!s%'!z@&]O1S1^O1O2O2S1_!sa'Lg00G[S1`Q1Df:f1O3S1!tb$NQ1aQ!wD%!z7%i201ipB1120O2!s$'g00HmS1bQ1>!s%$bQ!z]$!uI%IGS1cQ1Gp,3RNGg00JOS1dp,2fxf?g00KPS1eQ1<Q!y>01!s+'!s%/2!s/1!s+%!}7$fO1S1g!yT,hO1S1i!s4'j!yo,!s9'kg00L3S1lO3S1mf=g00LOS1nO5Q!tk'1g00MbS1o!}I%NBS1pf:!{S&Q!u&3!tg2!u?/h!tM3!tU,qQ!tP%rQ!uz6!s%/!u96s!sb&tn010!s#$20000f0Q1nO5!|-$Q1Ef>f0g00N_S1uQ1Df<!{l$P1S1vf9O1O4f;!|Y'QBS1w!|N%2sa!|,$1!~o-g00RSS1xf:!z&'O2O7Q16Q15O1S1y!zg$og00S0S1z!tE$T7S1{!y7$URS1|O3S1}!sM$=g00V2S1~f3f1O2S20Q1~fAf1O2O3!z%'11r!z%$!zm$O2i222m'pB012!s4$31R!s3$3O2f0Q!~dJ=f<Q!~_/;!~_W!}I0<O2S21Q!~S0Q1Yf=!~9-Q1Z!s62[!s6'f;!~D5;O2Q!~<+!}\,Q!}W%=!}W$22!}W%22!}W0!}R3!t%3=O2!ty5>!ty2!s61[!s6'f<!ty/21!tr>>!tr%3!tr&3!tr>Q!#3?6Q!#3:,!}H+CQ1mfAQ!}\1Q!}W$Q1pf>!}R+rQ!{|CBf0Q!{w%@f>Q1vf=!{r$?!sG&!{m>Q1xf>!{h1yQ!{<'Q!{-%E!{:%4!{1'!{+/!z~'!zy/!wf-?O2S25!wi5A!wi2!s61[!s6'f?!wi05!wi>A!wi%6!wi&6!wi@!tR$B!tR2!s61[!s6'f@!{85@!{8@B!tY%7!tY&7!tY<!yBMGQ1mfE!yB<B!yBNF!yB+DfBQ1vfA!yB$C!yBIB!yBBI!#5J-!y?CYfD!wJ2E!wJ2!s6&fC!wJ5C!wJ@E!wJ%8!wJ&8!wJ>!tG$F!tG2!s6&fD!tG5D!tG@F!tG%9!tG&9!tG:!xiMKQ1mfI!xi<F!xiNJ!xi+HfFQ1vfE!xi$G!xiIF!xiBM!xiOZfH!w8-g00W3S2:fI!s;%!#>x6!#C}'2;O1S2<O1S2=!#>|%2>O3Q2:fIQ1xg00X7S2?!sp%g00XTS2@!sx'!si&A!#D~&!s6&BO2S2CO2S2DQ!#IXD!th5!s%D^!t6%EO1!s$QS2F!s,%GO2S2HQ1OQ!uq%I!zW&[fJ!zi&H!zi5H!zi@J!zi%J!zi&J!zidOQ1mfM!zi<J!ziNN!zi+LfJQ1vfI!zi$K!ziIJ!ziBQ!ziK!sH%f0Q2:fK!zZ&!z''LQ2HQ!wN-M!wN&K!wN5K!wN@M!wN%K!wN&K!wN<!t5$N!t5&L!t55L!t5@N!t5%L!t5&L!t58!x[MSQ1mfQ!x[<N!x[NR!x[+PfNQ1vfM!x[$O!x[IN!x[BU!#4FN[fP!v~&N!v~5O!v~@Q!v~%M!v~&M!v~:!sy1P!sy@R!sy%N!sy&N!sy6!wwMWQ1mfU!ww<R!wwNV!ww+TfRQ1vfQ!ww$S!wwIR!wwBY!wwO!vj-R!vj@U!vj%O!vj&O!vj6g00Y1!#N6/3mem!#N<3dsp,2ra!#NF%!u\$3RNGp,2HHfWfV!#:b&!#NV,U!#NVQg00ZIg00ZdS2P!#3~+2S2Q!#;u$\5S2Rp,1S!#:M3!#VO1fO1S2SO1S2T!#9?$U!#9U0V!t+,4S2WQ1JQ2Rg00]CS2Xp,1pO1!uo'!sN-Y!sN%!s:+!u}$!tY,2TO1S2ZO1S2[O1O4S2\!sW'1SQ2V!#68%4S2]!s>%Q!t:1!sF,^!ue%^PS2_!w`%!#7&'S2`!sc$!s>$!#72&S2a!sX%_YS2b!w_'!sZ-cQ!s='!sY,dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lg00`[S2m!#]8&!#>_L!#>e,!#@D&!s$CS2n!u0%O2S2o!ua$QQ2lO2S2pQ2m!{a%g00a6S2q!z2'OQ1:O1S2rO2S2sQ1LO3S2t!sc$oQ2pO2S2up,4HFB0O3O3O3fIfPOCQ1FQ1GfV!yh%H!#Y:&aVS2vQ1G!#Bn9!uQ2!#AA0!#@5$w!uH1x!s,%y!ub5z!t2:1Q!sT7{!t`=!s/$!t7%!s^5|!#YL;fW!}g0V!#Y?R;!vP%bWS2}fWO1!s5%d8S2~g00e?!t<%!x=&30fXfW!#?,$Wg00fMS31p,2spg00fjS32O2S33Q32O3!#BaP\Q1mfZ!#83;W!#83M[!#83'YfWQ1vfVO1O4fX!#83HW!#83A^!#83KJQ!zB%2zQ2{Q!x1?Y!x10X!x1WQ2}fZ!x+$Q2~Q30f[fZ!wn%ZQ!wW0!sP$[!sP/\f[!sP%[!sP,!x#M`Q1mf^!x#<[!x#N_!x#+]f[Q1vfZ!x#$\!x#I[!x#Bb!#=4M2}f]!vA/_f^!vA%^!vA/!sD'`f_!sD%_!sD'!v]MdQ1mfb!v]<_!v]Nc!v]+af_Q1vf^!v]$`!v]I_!v]Bf!v]O!v5$bfa!v5%b!v5'p,3HLbg00h?!{s%!{l/!tu&!#A3%p,1SO2S34!s5$x!#8-&2S35Q2@Q!#Rg$2EO1S36O2S37O2O2S38!sj/!#=3'O2!sl%!#=D1O2S39Q!sa'!#sY%iAS3;Q1KQ35!sf239!tc%O2S3<Q!#=X+!tl'!#8#-4O1S3=O1S3>O1S3?!sj%OQ18O1S3!#`$%!sf>!#9:'ZO1S3AO1O1S3B!#8`'2Q2A!sjA1Q!sU01OQ17O1S3CO3!#?`'!v'1!~~$O2S3DO2S3EO2S3F!{-MiQ1mfg!{-<d!{-Nh!{-+ffdQ1vfc!{-$e!{-Id!{-Bk!{-N38Q3FQ1JQ3:Q3E!v'MmQ1mfk!v'<h!v'Nl!v'+jfhQ1vfg!v'$i!v'Ih!v'Bo!v'O!uz%JQ3<Q3D!v'MqQ1mfo!v'<l!v'Np!v'+nflQ1vfk!v'$m!v'Il!v'Bs!v'O<Q3Dg00i[!#=xHp!#=x/o!#=xQS3GfFO<!#4O$j`S3H!tD/fp!t;'Q3GO8!sL%kkS3IQ1G!sC%Q3G!#GA&m5S3JQ3G!#Cp&nLS3K!sO'p!sO'Q2~!uC-fp!#3s%:!su&1H!s7,!#3N3!#yM$oUS3L!v~$A!sl'0O1g00onS3MQ1@O1S3NO3O1S3OQ!sQ'frf1O1Q!s?%!wP%i241x!wU$4!wU%!s$'!zJ$!v$1q!v$+!w5/p!w5TP!ve$Q!v`%!s{$Q3P!v7%3JQ3P!#>Z$!vV%q!vV%P!vV7q!vE+q!vV3q!vV7Q!v%/s!v%4!u|5!}=MvQ1mft!}=<q!}=Nu!}=+sfqQ1vfp!}=$r!}=Iq!}=Bx!}=O!xm1s!xm8r!#GvR!xj-t!w}%!st-s!ycTQ!yO,Q!yO/t!yO%Q!yO7t!y>+t!yO3t!yODv!yOH!uY'u!uY4t!uYTR!uY,R!uY/u!uY%R!uY7u!uH+u!uY3u!uYDw!uYD!|$MzQ1mfx!|$<u!|$Ny!|$+wfuQ1vft!|$$v!|$Iu!|$B|!|$O!xJ$w!xJ4v!{sS!xG'!sk/w!y7TS!y+/x!y+%S!y+7x!xs+x!y+3x!y+Dz!y+F!uC4x!uCTT!uC/y!uC%T!uC7y!u2+y!uC3y!uCD{!uCB!{GM~Q1mf|!{G<y!{GN}!{G+{fyQ1vfx!{G$z!{GIy!{GAp+01A!{JO!x71z!{AS!x4-|!#9+3{!|7X!xn1|!x]+|!xn3|!xnD~!xnD!u3'}!u34|!u3f}!tz+}!u33}!u3Cp+01@!u6@!z|Lp+01CQ1m!y3$!{&<}!{&Mp+01!$9-'!tw%}Q1vf|!{0$~!{0I}!{0EE!{0OKQ1G!tZ$!x94~!x9e!vY$!x''!s3$!x?2!vz%!xBFC!xBB!tG6B!t3/B!tG6B!tGGD!tG>!yaPG!ya&!$9J;!tu&!ydOF!yd/!s'$BQ1v!w<%1O4!vW$!ymH!sa&!ypC!$9bN!wV4D!wB/E!wV6E!wVGG!wV@!sq'F!t,6F!t,GH!t,<!x[PK!x[&I!x[?F!x[QJ!x[/H!uH%!x[%E!x['G!x[LF!x[E!$9TN!w$%H!w<6I!w<GK!w<>!so'J!soGL!so:!x'PO!x'&M!x'?J!x'QN!x'/L!uF%!x'%I!x''K!x'LJ!x'EQ!x'TL!v~GO!v~:g010P!#]#G!#9V'!v4$!w,$!#9^OfcOGQ1Jg011]S3U!#:\%N!#hV%g012`S3Vp!$Lk$2S3WQ3Cg0142S3XQ3Xg014QS3Y!#iN$Z!$M>'!$-q$!t]$!vs%JQ!t'0Q3WQ2AO2S3[Q3CQ!s`5,2DLO2S3\!sc6!{}%!$%471Q2SO1S3]!#|h12S3^!t7$X!s%$ZO1S3_O1S3`!so$!$]u48O1S3a!sf'S3b!s,%c!tm+HPO2S3d!tmE!s|/!#l>$>!s},eO1S3f!tu/g!zK'!tw$YO1Q!tC-D!tC$h!v2J!$08/2S3iQ2A!w1$\!sw+BCO2S3j!sw$g0150S3k!uA@2Q3e!s|1lQ3`!z#$O5!td$!sf>2Q!ub1m!sa&M!saG!#pV%[!tL-!sk$n!xC'!s%%`O1S3oO1S3pO1S3qO1S3r!{[$!t3H!tt%A!t33sQ!sk$SLO5!sh1!|7,62!|4'Q3@O2S3t!uT%MCO5O2!s$3!x/0OQ!|f$Q!|O8N!|O4OQ!|D5!|74OQ!{X&`Q3cQ!zg4OQ!z$9!ys4OQ!yN/!yA&!uz,OQ!xo<OQ!xO<OQ3nQ!w]9OQ!w39OQ!vo?!#:/OT!#:/%R!#:/>O!#:/PS!#:/-Q!u#%!#:/$N!#:/&P!#:/KO!#:/DV!#K[N!x:'Q!y~?P!y~4R!y~GR!y~AR!y~KR!y~AR!y~=R!y~=R!y~=R!y~:R!y~B!u%-S!v>GS!v>AS!v>KS!v>AS!v>=S!v>=S!v>=S!v>:S!v>>!}<PX!}<&V!}<?S!}<QW!}</U!t}%!}<%R!}<'T!}<LS!}<EZ!}<WU!yMGV!yMAV!yMKV!yMAV!yM=V!yM=V!yM=V!yM:V!yM@!u#-W!uoAW!uoKW!uoAW!uo=W!uo=W!uo=W!uo:W!uo<!|<P\!|<&Z!|<?W!|<Q[!|</Y!t{%!|<%V!|<'X!|<LW!|<E^!|<WY!x~AZ!x~KZ!x~AZ!x~=Z!x~=Z!x~=Z!x~:Z!x~>!t}-[!uNK[!uNA[!uN=[!uN=[!uN=[!uN:[!uN:!{LP`!{L&^!{L?[!{LQ_!{L/]!ty%!{L%Z!{L'\!{LL[!{LEb!{LW]!x]K^!x]A^!x]=^!x]=^!x]=^!x]:^!x]<!t{-_!t{A_!t{=_!t{=_!t{=_!t{:_!t{8!zXPd!zX&b!zX?_!zXQc!zX/a!tw%!zX%^!zX'`!zXL_!zXEf!zXWa!x2Ab!x2=b!x2=b!x2=b!x2:b!x2:!sa-c!tZ=c!tZ=c!tZ=c!tZ:c!tZ6!ydPh!yd&f!yd?c!ydQg!yd/e!tu%!yd%b!yd'd!ydLc!ydEj!ydO!vX'e!wi=f!wi=f!wi=f!wi:f!wi8!s_-g!t==g!t==g!t=:g!t=4!x~Pl!x~&j!x~?g!x~Qk!x~/i!ts%!x~%f!x~'h!x~Lg!x~En!x~Wi!wL=j!wL=j!wL:j!wL6!s]-k!sx=k!sx:k!sx2!xDO20!xD&n!xD?k!xDQo!xD/!t+$k!xD&j!xD'l!xDLk!xDD22!xDWm!w/=n!w/:n!w/4!s[-o!s[:o!s[0!wbP4!wb%22!wb?o!wbP23!wb-21!to%!wb%n!wb&20!wbLo!wbE6!wbV21!vj922!vj0p,3Hcfg017=!#t%$!$y>&!#u+1p,2spQ3!#ap%1JQ1KQ32!s<$O2Q1K!sF&7O2S3uO2S3vQ1!$]B'!$aC%S3w!s;$:!t4%!s=,x!xs$!$_j&33!sx,p!$_f'y!sG'9!sG0!tu+!sL%zO2S3{O2S3|O2S3}!yAP9!yA&7!yA>24!yAQ8!yA/6!zO&v!y[$!yA'5!yAK24!yAE;!yAOvQ3}!wA$wQ3|!vIP=!vI&;!vI?8!vIQ<!vI/:!sg$!vI&7!vI'9!vIL8!vIE?!vIO!v@%JQ3xQ3{!vIPA!vI&?!vI?<!vIQ@!vI/>!sg$!vI&;!vI'=!vIL<!vIEC!vIO!v@%JQ3yQ3z!vIPE!vI&C!vI?@!vIQD!vI/B!sg$!vI&?!vI'A!vIL@!vIEG!vIOyQ3zg018WS3~p,1S!#yG$40Q!$ol%L!s7$!$oB&q!sI-1O!%2-+000S42Q3~!u2$Q2rO2S43!$pd&2saO2S4!sw'!sD%5!sz-!sZ,6!s{37Q1li256__sat9pB2125i267!s6$10!s7$6S48g019HS49Q1D!s%%g019dS4:g01:DS4;O1g01;0S4<Q!s3'PS4=!sP%;nS4>Q1Df2O2S4?f1Q!s5%3O2S4@O4S4Ag01<LS4BQ1D!sd$<jS4Cg01=NS4D!s;'>9S4Eg01>XS4FQ4Fg01?8S4Gg01?XS4HQ!sQ&Q4EQ!sG$Q!sB$@<S4I!sB;`S4J!tt%AKS4K!s1&nS4L!u_$!tq$Mg01BQS4NQ1DQ2VO2S4OO3S4Pg01C4S4QQ!sT&!%Hd%2S4RO4g01C[S4SO7Q!tM9Q!tH$Q!tC$Q4R!sk'1!sk+TO3S4UQ4QQ4MO4Q4SO7O7S4VQ3MQ4FO1Q4VO8g01D;!t,,GO2S4Wg01D]f0f2g01EOS4XQ1og01EiS4YO2S4Z!{<$og01FIf0f2O2Q4YO3dg01G5!tT$Lf1O3O4S4[i274__ff!x{$7i288__varmap!s8$8i295__wit!s5$9i2:4__x1!{m$:i2;4__x!{{%;i2<4__x3!s4$<!yc+!#>8%1xf0!v}&\f!$x0'f1!yM%]f!%Di$!sR+1!sR&^!u5$!s:%2!yj%_!}Z$!%;W-:!s+$;!s+$<f0!#A&$!#A9,1Sp!$=}$i2=7__arith!uF$=i2>;liafast_de!uj%>!%8N-!$8'04S4`eQ4`Q48Q!|>+4:!{|$Q!|+&Q!|#$Q4?f1g01GTS4a!x+$O4S4bQ!{k&Q4C!yK9!{M8!yyK!zv$cQ4Qg01H2S4d!s?$MQ!{B%1!%8W@1!$yh$4eO1S4!$1v'S4!%lN'O1S4hO2S4iO3S4j!zr&S4k!tmBM!{J$R!sV+lO7!{J,!uf]jQ!tW%m!t,2nQ4kO7O8Q4WQ4[!{>%!{2%!{%%!zy%!zq%!z`04^Q31f0Q!u[%o!z5$f0f!}c$p!zZ-Q31f1!sL&q!s-$!{&%r!ze'!zy&sQ4q!zg9f!$=t%2spf4O3!zI%!z:+Q!%6a%!t1&tQ4h!zM&O4S4ueQ4u!z>0!zA7A!z#x!#4\$!xh,vQ!x;HnQ4v!wXK!#3C84]Q!wW$!wN'!w2%4_!w$<!~i<!w9%4!w93!w+$!~L6weQ4wp,3HASQ2Pp!$Hw%2!wF%p-0!s%%!wI8>Q1D!yS%x!wSYg01HUS4y!sB:I9S4z!sB7f3O6S4{!x:BP!x:$!#;;$GO2S4|!#9{'Q!tB9Q!t=:4O6S4}!t=Fg01I]S4~!s7$!tH%AO2S50Q10Q3]O1O3S51!yt'52!tZ$!ys+!vY:y!{-V!#5e$LO2S53!#<o/S54!u\;5O6S55O7S56!tb,!tK954Q52O7S57O8!{\Ci2?4__p!#<?$?i2@4__p!#<?$@i2A4__p!#<?$A!z+03;Q1Jf1!{l$\!x/$O2Q1Jf2!s8'!%61&3]O1S58O2S59O2S5:!sP&!#Dp$!z^$5;f4O2S5<!s=,2O2S5=!sr$sQ!s_%>!#E40!|{-?!s+$@!s+$Af0!#5\$!#4`&2S5?!#VW$5@!s@$!%KTL!#:5'!s%PQ!$CZ/!s$VS5A!#W^$Q34p,1Sf2p+01SO6!#3:-i2B1X!s1$BQ1J!#Ig%5?!vJ&BO2p,3HAFQ2P!#Xv%!#39G!#3/Y!{k<!~bC!#<%$!~WF}!soG!}q+!}n|i!}c0Q55!t6/!swV!~\&!#:o&!#@VF!u[/8!#:qG?!~'%!}{A1xQ4o!#>/$5C!~-35C!yn$!}p-4hf1O2f4!~%-Q31f2!sh$O2S5DQ1Kf2!zM&E!}qL3u!t>$AQ4t!#Qo'4tO2S5F!#<%$2fD!{o1!{j,5F!#`d'!tE%G!{l&!#<$'!~m%H!s;&!s/&!|2$4t!u0$p,3HRS!%XG'!s['3!s>$F!%X_+!sU%3g01J@!s<,1xQ2?!sZ%CO2S5I!#:w$5J!#C:$Q2?Q31Q5?!#U\+S5K!sR&LQ5IO2!s@/M!tE%S8Q1V!xm$1Q1L!s:%tt!w<'!$S9011Q2;O1S5NO1S5O!#3W+PQ!$YR,5Q!sd'x!s=+g01KZS5RQ3C!&#j+2!t_&!t0%!&5m&5S!xc,!$,_%!sX,!s<$!$?S'cO2S5TO2S5UO2S5VO2g01L7!sE&!uM%2q!tS+Q3!v%$W!u^$g01MK!sP'!t<+1Q4e!tT%Xg01NaS5Y!tI/!s4'Q1OQ3b!ud%Z!tD$P:!tD0!$K]+xQ5RQ2AQ!so/!#ZC'!w4$sa!tO$!wK%6!%[p$5[!tc&!#GQ&!#9M-3?!w@,\O2!#Y:&5]!z^&a!s\/4gO1S5^!|D%_O2O2!%\d%g01QPp!%K|3!#\O%3!%`='!#jq$2tQ2u!#^lO[!#^l%Y!#^l>V!#^lPZ!#^l-X!sg$!#^l%U!#^l&W!#^lKV!#^lD]!#^lM!v@&!%`n%!vIP_!vI&]!vI?Z!vIQ^!vI/\!sg$!vI&Y!vI'[!vILZ!vIEa!vIO!v@%!%dv%!vIPc!vI&a!vI?^!vIQb!vI/`!sg$!vI&]!vI'_!vIL^!vIEe!vIO!v@%JQ2WQ2k!vIPg!vI&e!vI?b!vIQf!vI/d!sg$!vI&a!vI'c!vILb!vIEi!vIO!v@%JQ2YQ2j!vIPk!vI&i!vI?f!vIQj!vI/h!sg$!vI&e!vI'g!vILf!vIEm!vIO!v@%JQ2\Q2i!vIPo!vI&m!vI?j!vIQn!vI/l!sg$!vI&i!vI'k!vILj!vID31!vIO!v@%JQ2]Q2h!vIO33!vI%31!vI?n!vIP32!vI-30!sg$!vI&m!vI'o!vILn!vIE5!vIO!v@%JQ2^Q2g!vIP7!vI&5!vI>32!vIQ6!vI/4!sg$!vI%31!vI&33!vIK32!vIE9!vIO!v@%JQ2`Q2f!vIP;!vI&9!vI?6!vIQ:!vI/8!sg$!vI&5!vI'7!vIL6!vIE=!vIO!v@%JQ2aQ2e!vIP?!vI&=!vI?:!vIQ>!vI/<!sg$!vI&9!vI';!vIL:!vIE!%DnN!v@&JQ2cQ2d!vIP!%?x%3A!vI?>!vIQ!%?{-3@!sg$!vI&=!vI'?!vIL>!vIE!%@/N!v@$fQQ2Q!#]N-!#]K~!#]KKK!#Z'&!#gh$>O2S5`O3S5a!#]di!so%!#hW,b!#]g/5b!#[=O!#[48f0!u0&c!#[33c!#Y5%dO!#{@+1!sT&e!sB$!#Ze:f0!#Z\$!#QO%!#Z_%!s4'S5f!s1%f2!#of0!#Za&!#f5$3!&7%'5g!t<$g01R_S5h!sA'CO2!%4K&DQ2C!#T?%iO1S5j!s<%!sP&!#U2%CQ2DO2Q!&1q'!#Yg$k!zI,g01S@S5l!t//1NQ1L!sQ&m!{i$KQ1LQ5k!sB%5k!sB$!v%'g01SgS5n!sh2!tk%2S5o!sh$!s7$!sh%KQ5k!sB$!sh-TNS5p!sh/5i!u['D!#[A$!sP'U4S5q!sP85k!w4&!sS&!sa$D!t;$DQ1lQ!$020UZS5rQ4;g01V:S5sg01VfS5t!sD%WOS5u!yO$`O2S5vQ!s?$Q!s:&_O2S5w!s:1!$b-$O2S5xg01X8S5y!sq%XaS5z!sI$@O2S5{!sW'YO2S5|O3S5}!&5{$g01YJS5~O2Q!th$Q5s!t11oO2S60Q!tr'Z6S61!s1&_S62!s1%[@S63!#_/&64Q5wO3!sm1ZO2S65Q!tE'Q!t@$!#3`%!s7$!#zgMC!#fvVg01[^S66Q!#t<$!#t1$1!&S-&O3S67!~]'68!#h2fT!su+9!#56ATQ66Q!tM+O7O8!#jjC!s=8g01\ES6:!u%U67g01\iS6;Q53!tV'6S6<!tW,!u8@RQ6;Q!$6+&]PS6=!s|%Q4MO3S6>Q4TO!s~+!uTE!#8\ERQ5`O3!#7]/!s}a!#9R$nO2S6?!$,6/!#xJE!#m\E!z402Q1gO1S6@!{b$!y='A!#mw$!#m{I!$%n3!#64,f3O2S6BQ1Nf3!#65/Q5ig01^3S6C!s7%S6D!#4w$f3!#7d'f2O2S6Ef4!#7W+!#:3%3Q2>O!#mz$Q1KQ2n!#nN'!'#G$!#y{+6@O1S6FO2S6G!tM,!s+8!$'H3f2!#:T%3f7f8f9f_O7!#:\31i2C1q!s1$Ci2D2H!$/z$Di2E2H2!s2$Ei2F2H1!s2$Fi2G2H!$@O$Gi2H1H!s1$H!#9_+2DO2S6H!uN$DQ6GO2S6IO2g01^PS6J!#;m'!$+g&IfS!#o4%!#84$!#A\3!$7j$!#4{+!#39E!zB%IO2S6K!#tP'!xx9!u+'IO2f!uM%=i2I7!$:8%!s7$IS6L!tkg!~'%!tk%3@O2Q6K!}0%!}A%5`!$8|,]O1S6MO2S6N!{@+!u9?5RQ3@!u<$Q1xQ2>Q6MO2!uI,!u>'OO9Q2R!&LE$!#rj%4Q!w[-!wd,2IfTfTQ6LQ!s[0!#@t+!s^2!$=K%IfU!#tS%!s`5!$6G&6Pp+03@Q1Ip+03!sy&p,2mcp+03Dp+03CO5!%GV$_eS6Qp+03J!sM2EO4!#Ht%!#Hq$JQ1eQ15Q1OQ3aO1S6R!&~l$6S!z:$a<S6T!t,$!&si$!#L/MM!#L/%K!#L/>H!#L/PL!#L/-J!sg$!#L/%G!#L/&I!#L/KH!#L/DO!#L/M!w6%L!w62!&/<&1b@S6U!tb0!vC$!sU-O6!u/$!wc-M!wc&2I!w[&VO2Q!wV%H!wV%!sS61OQ3=O1S6W!s[&X!s[$!%R:%5RQ3C!sg%2O2O1!&DV$!sm-NQ6S!t43!xdNQ!xd&O!xd?L!xdQP!xd/N!sg$!xd&K!xd'M!xdLL!xdES!xdK!sH%f0Q!xH6O!xH@P!ws&6M!wk&Y!wk'!~z'rO2S6ZO1S6[!%_M$!se71O!#~>$6\!sm&]!sm%2HO1S6^!s_@5NO1S6_!s_&`!tN,!vJ$!vB+1S6a!sn@12Q1]O1O1S6b!ss&c!ss&!sk&1S6d!si@4fO1S6e!sd&f!sd%3WO1S6g!u:AOO1S6h!s_&i!us&GO1S6j!t@AeO1S6k!s_&l!{W%,2sa!|e4!u`/1!vS$O1S6m!s`&n!s`&3FB!sa$!y>%!s$%!tM3QQ!}v-L!t74QQ!}`:L!}`:R!}`/L!}`TU!}`&S!}`?P!}`QT!}`/R!v]&!}`$O!}`'Q!}`LP!}`EW!}`Q!}f+!ve2!}3$!|u6SQ!|_%^!sA8!|A$a!sA8!{g$d!sA8!{D$g!sA8!z~$j!sA8!z`?SQ!zEPT!uK=T!uK=T!uK=T!uK=T!uK=T!uKAT!uK?!sr3U!|h/P!sr4U!|h;P!|h:V!|h/P!|hTY!|h&W!|h?T!|hQX!|h/V!v@%!|h%S!|h'U!|hLT!|hE[!|hfV!z$=W!z$=W!z$=W!z$=W!z$=W!z$AW!z$OX!u-=X!u-=X!u-=X!u-=X!u-AX!u-=!sp3Y!|-/T!sp4Y!|-;T!|-:Z!|-/T!|-T]!|-&[!|-?X!|-Q\!|-/Z!v>%!|-%W!|-'Y!|-LX!|-E_!|-fZ!yc=[!yc=[!yc=[!yc=[!ycA[!ycM\!ti=\!ti=\!ti=\!tiA\!ti;!sn3]!{L/X!sn4]!{L;X!{L:^!{L/X!{LTa!{L&_!{L?\!{LQ`!{L/^!v<%!{L%[!{L']!{LL\!{LEc!{Lf^!yF=_!yF=_!yF=_!yFA_!yFK`!tL=`!tL=`!tLA`!tL9!sl3a!zj/\!sl4a!zj;\!zj:b!zj/\!zjTe!zj&c!zj?`!zjQd!zj/b!v:%!zj%_!zj'a!zjL`!zjEg!zjfb!y%=c!y%=c!y%Ac!y%Id!t/=d!t/Ad!t/7!sj3e!z0/`!sj4e!z0;`!z0:f!z0/`!z0Ti!z0&g!z0?d!z0Qh!z0/f!v8%!z0%c!z0'e!z0Ld!z0Ek!z0ff!xd=g!xdAg!xdGh!sjAh!sj5!sh3i!yN/d!sh4i!yN;d!yN:j!yN/d!yNTm!yN&k!yN?h!yNQl!yN/j!v6%!yN%g!yN'i!yNLh!yNEo!yNfj!xGAk!xGEl!xG/g!sh4l!xG;g!xG/!sy1m!sy/h!sy4m!sy;h!sy'!sU0n!y@/h!y@S41!y@&o!y@?l!y@P40!y@/n!vE%!y@%k!y@'m!y@Ll!y@D43!#hXS!v_/o!wU/j!v~340!wU;k!wU741!wU/kO1O3g01cO!uj$!vd&g01d1S6o!s^$D!s@-3!w5&!sO'O2!s7&!$MC+oQ!s^/o!s^+!x`N8!x`%46!x`8f3!xSJ7!xS-45!wM$!xS%42!xS&44!xSK43!xSE:!#skK1!v?+40!v?&S6pg01dTS6qg01e5S6rg01f=S6sQ1G!tz$g01gCS6t!v9$g01hGS6uQ1DQ5rQ1Dp,1S!s0%!xr$!s9%2sa!s1'3FB!s2+2mc!s1&!x~$!s\%1L!s/2!yr%4:Q1DO1!$6,$!s$/g01hdS6v!s0$ikS6w!#pA%43!&IW/!&IM%O6g01k9S6xO4S6yO3S6zg01l=g01mES6{g01nMS6|g01oUS6}!&Al0!s%brO1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7Hg020]Q!uN2!sB%IO1S7JO1S7KO1S7LO1S7MQ2AO2O2S7NQ2BO2S7OQ2G!s]$YO1g021eS7PQ1LO1O4S7QQ5rQ6rg022mS7RQ4Yg0245S7SQ!sL&Q!sT-T!sT%Q!sO$Q7SQ6|Q7M!sH$!#rJ'7UO2S7VQ6|Q6}Q7KO1Q!s9%WO4S7XQ4:Q6rO1O3S7YO3S7Zg024gS7[!zn'!$%K&!#4D&!z'%!$1Q$2AO2S7\!uW%]p+03M!$Ie'Q!$IbX!$5l<{O7S7^!$Gm+4!$GmHS7_!t\&1!$4~&0O2S7`f1O2S7aQ5;!~J-!$G6%S7bf0Q5@p,1Sp+03?O!%;k/S7c!$1^i66Q4O!$/@C!$FK$V!$/037d!w5y4{Q52!$:J-!$:0?P!$:062!'l9&7eO1!$=D-!$LhF!wv'f1Q5:O!%3Z$^!$8]+!sy$2O!$L65f0!%0C%p+01_!w{3f!%/j5!s%2!$F42y!s+$!$Fz$CO2S7g!$EY&qO2S7hO3S7i!sS&61!s+$2!s+$3!uy$!$D<$2S7j!s]'pO2S7kO3S7l!t2'v!t;6!|h%mQ5wO3S7n!sH07gQ5xO3S7oQ5|O3S7pO3O3S7q!$G1+!u=2!$H@&!sg,65O3S7r!sg&s!$Gi5S7t!%Jp2!s+/>Q1Df4O2S7uf6!{]'O4f2!sG06O2S7v!sG/O4f1!sp65O2S7w!sp03!s[/S7!{2E!$G<B;!%Rb%4eO2S7y!$A`&7z!$Cq`!%S^$8O2S7{!$F7'!$;,%50!sF&3=O2S7|O3!$:|,3!y1%}!$C;+7~!%?U|5PO2S80!$Ec/S8!$KZX!$G\'!$=c/CO2S82Q7{O3S83O!$?k,5SO2S84!tD+5!tDX7}Q4QQ7{!sm+6!%Ab:8O6S87!%8W$S88!vsZ69!t-;9O6S89O7S8:!ww[!t#9:O6S8;!u}ByQ66Q7!$]>&S8<O7S8=!$Ps_!$Jt%K!xK-MQ4RO3S8>!xS'T!#823!#54$3S8?O3O3S8@!ta+A!t=A8@Q66Q4P!#8d&7S8B!$Ks&!$KuNi2J4__x4!s4$Ji2K4__x5!s4$Ki2L4__x6!s4$L!#9O%B!%;P9!s%3VQ1Df2f4O3S8C!s5&4!%33'f6O!%3+/S8!#?C&5Pf3O2S8E!#?S&xf3!#O0$f!&#N$!{p%F!sE'!sj%f5O2S8Gf8!#K/$S8!$Jg+!sA%If:O2S8JQ1Jf<Q1Nf8f9O2S8KO2S8L!sS%f5Q1xQ1xf5!tm$5Rf7Q7\O2S8MO2S8NO2S8OQ1NQ8N!sL$!%;T$8P!t@%Q!#X'-!s+8!$Mo1!s+$J!s+$K!s+$L!#<p$!s+$!%HZ0!$>^&S8RQ1K!#Jy&mcO2Q5T!%6w'!#Ne%!%7?%!#Nk$!%8h&p!%G,+p+01V!#Qb%3HmcO>!#=z-O:Q1bQ4<!'Ie$8SQ8S!#Xd&?Q8SO1g026<!#FY%5!#Ss$g027<S8TQ!#NR$7Q!#NMf2!#NM>1!#NM<Q6vO3Q!#NC+4!#NC8Q6xO4S8UQ7OO2!$g$$!&CV'O4g028@S8VQ8Sf0O2!#V8%Dg028bf0O1Q8TQ8U!#Jh'2O3O2i2M2bs!|%$!yF$WeQ!#Qj+Q6yQ7QO4S8XeQ6qQ6rQ6zQ7TQ7YQ4X!uU%!#b7%DQ8T!sU$!t''S8YQ8YO3!sv4TO4eS8Z!sv-!#KT'!#FT/!#Bt4!#BG%4Q65O3Q5|!#@L3!#@G+b!#>t`MQ6;!#;u-[!#8=Z}!%]@1!#<LEMQ7}O3!#?8+4RQ!#>j-8\!#6&O?!#5@,VQ1Df0f1O3S8]Q1Jf3Q1K!%j$$!x4+1xf!%Ee-8^!#4z$!#5L,!~~@?!~Z++043O2S8!&F3$!s5$!~%$3nO5!}q/!yT1VO2!s1'W!#6a$`!yW4XO4eg029_S8a!yY%O2S8bO6O6O6g02:@S8c!sX/!#S4%QQ7ZO3O4S8deQ8dg02;GS8e!si$!t0'5Q8UO3S8f!s['X!s/'!#S{'Q!#SB+O3S8gO3S8hf0O4Q!tD+5Q8UQ8hO4S8ieQ8ig02<US8j!#`X/8Q6YO2S8k!$@C648Q6]O2S8lQ6^O3S8m!sG6`O2S8nQ6aO3S8o!sG6cO2S8pQ6dO3S8q!sG6fO2S8rQ6!u;$s!sG6iO2S8tQ6jO3S8u!sG6lO2S8v!#ix-S8w!sN6nO2S8x!#j%/S8y!sO6VO2S8z!#cg$43!sN%{!sN6XO2S8|!#df-!sW$Q!#W=%8}!sa%~!sa6SO2S90!t1&2!sN$91Q49O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S9!sN$:O2fUQ8jQ8mQ9:fQ!s1$oQ99fM!s1$qQ98fI!s1$sQ97fE!s1$uQ96fA!s1$wQ95f=!s1$yQ94f<!s1${Q93f8!s1$~Q92g02=0S9;Q1=!#gH443!u`$9<O1!uU$VQ1=f0!v034!v0&O1O3i2N1b!~u$Ng02=!#KX$!t$$6TQ9<Q8}!#7}&=!~>%Q6T!%\0&!#3K&!%lc@!#56D!#E/'82!$l>$3S9=Q6;Q!#Du'!$i,V!#4k&Q1x!%pI%9>!#B_%!vB$?O2S9@Q1xQ!s>$f2!y>'9AO3!#@t4f0p!}}$!#?o-!#VT0!t@&!vS$O3eO8Q8|f7O6Q8jQ!yc$f6Q1lO4!s$7!zQ,8kQ6TQ!#?j'8!#?jg3!#?j>2!#?jL5!#?j>9B!#b9&JO1S9CQ7PQ2rO!w@$D!#nv&!u]+l!u]&!s\&{Q9CQ2BO2!s\$GO1S9EO2S9F!s_4n!s_,7W!sD4p!sD-U!sD4r!sD-H!sD4t!sD,9E!sD4v!u#-}Q7IO1S9G!sL4x!sj-C!sD4z!tN-M!sD4|!sD-N!sD390!tN0!#h?+LO1S9HO1S9!ta$!wB$K!sd&4!%`:%!s$3S9LeQ9Leg02=kQ9B!z$%5rg02?3S9M!#DQ$?SS9NO2S9Og02@[S9P!{F$NQ6MQ9DO4Q5rQ9OQ!s=,\Q9F!s=6_Q7W!s=6bQ7U!s=6eQ7H!s=6hQ9E!s=6kQ9G!s=6mQ9C!s=52IQ7M!sT6WQ7N!s=6RQ9KO4Q4:Q9O!|+7O3O3S9QO3S9ReS9SQ9RQ8jQ!%kK%N!}d$1!%m{R!s%~!s%$RO1!s$AS9T!sIC!s$AS9UO1S9VO2S9WO2S9X!{+$!%gC'!s:$YQ1NQ3WQ!sM%ZO2S9!%_/$JQ4!v[%2sa!sD&\O2S9]!sD&5f!sD$3FB!sE'^O2S9!+ER$JQ8R!sc%!$cq%!um+1Q11Q!&+z+!tv%`O2S9aO2S9b!tq/p+044O2S9cQ1N!#;w$!sQ%dO2S9e!uD01LO2S9f!#k_%1!ty$gO2S9h!sM&!sB,SO2S9iO2S9j!t{'_!t/&!+iT$S9kO2S9l!#?^%mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tQ8jQ34Q9W!#=$%7_Q!#nn1B!#:C1!#m<z!#m/Q2EO!#lz,!#L}JMQ66!#b#%!xj%u!#Lr&9v!#mgT!%z>$!+0S$Q1Nf1!s{&w!#md@!vq3O4S9xQ8jQ9[Q9s!s/$YQ9Z!%@<2!#Qs55!#kR&x!#kD$9y!#Qv3S9z!#QyN!we981Q4}!%-FD!&#5-!#t[A4QQ8>!wB+{!#Q6QB!%?u01!#^r,1O2S9|f2O2Q5<!|r&4_O2!#Pq@!#\Y$f0Q5BQ5V!#C&/p!'#P&b!%s40!#r_;!#rV2!%:x&7rQ9yO3!#V`=!&;s'!s1'!#ns$f3Q4@O4O4!#{8Z5!#k`f82!#n^&]O2S9}O3S9~!#k`$!#kU+:0!#kU]9}!sm+1!#iL:6O6S:2!%}-`!t$97O6S:3!#zKM8>Q66Q!#3H+:4!#h@P!{20B!#gn:Jf3!#8{&xf1Q9?!#fx%!s;'!#fu%2!%|1$!#48$Jf6!#{-%!%|Z$Q1NQ4_Q9V!{mB<!{s/!s+$Af0Q34Q5TQ5Q!%w4,!|,98!#5'0Q8jQ9]Q9rQ8jQ44Q9\!|A9!#4O-!#ws-?f2!#wi,!$%F'O4S:5!#9]Z}!{pY!&Dk$!{d%7O2S:!#9;&5\O2S:7O3S:8Q!&6</:9Q55!&+lz!%6T%!te$:6Q4i!#`Z+::Q:!{%/54!#6ZW!zN9Jf!z6'31f1!ut$f0O2f!$Qm'5Df5O2Q5=!#6mF!yx+5GQ5_Q5[p!+`++!'@[&a!%;h0!yXD!y1v55!#uGG!wS+!y/%^O2!w[-;!xx^:2!tNA:6Q!%U:/:<!t9-9v!xmt!#fa$0!xq&^!#Oy&Q1Jf5Q5E!#AA$2!#3tD!xt4FQ5]!xtH!#3b%_Q9qQ8jQ5fQ9^!#\@+!#EkU!v}?!%G[%!&6h'!|g/!vvAS:=!vU$KQ2nf0O2!$8,1S:>f0!$DF%!'al$!{P5!uFY5b!xn0!ttA!zl$dQ!#F30!tg'ff!td1O4S:?!wC$bQ9pQ8jQ8RQ9a!#J[1!#MW&!&//+!#kw$!#vd$!$5`0:@!#Ff5!#B#7!$5&27O1O2S:AQ5v!%TB+w!#GA3!$4x${Q5xO3Q5}O3S:B!#T%%:C!#BiA!s+-7uf4!#9y-Df4Q4?!$3I-!#C3%4Q4@O4S:E!#C6E!z6?9}!$1x57{O3!#qq/:F!#9Vv!$1R%LQ1DQ2;O2S:G!t?+H!#D{]:GQ!#Db5IQ:!&LN^:3!#O[F!$1b+:J!#P=W`O2!sh+K!$,4R!s+$J!#6a/!$+_5!$+Y$!$+J+3!$+J0!#LS+2O2S:L!#DF+2!#hf%!#<v$5SO2S:M!$+U%1Jf7Q1Nf2!s6'Nf3!uD$!#7C1!$&yB!#M:+8RQ5U!&;#,!#DE4!#wD$1V!#DK$!~U%9!#3N0Q8jQ9eQ9o!s/$cQ9d!#3K2Kp+04!%u4&!s2%+041!#3F2N!#3F;1!$Az:{Q60O3Q:C!#NJC!~_15!~_/Of5!~_2!sM%w!sM/f5!#Ny%S:P!#~}e!{'-Q!|<D!#3cTy!#3c%S:!$$5':S!}L[!#3-;:IQ:3O7O7S:T!t'Z8!&KfA7{!~Q$!$B6':UO7S:!&me+!}w'!}yZK!~#C!$%O+3O3S:W!s5&!%\x'Af5!$7]1:XQ1JQ!$7S64!~2+f!+f+$:YQ1Jf9Q1Nf6f7O2S:ZO2S:[Q1Nf4!~8=!~>CK!~D@!$5i0!~I,+046f5!~K4;!~K6hQ9n!s/$fQ9gg02A!&hA$Kg02Ai!s1+B^O3Q1LO4S:\Q4Xg02CCg02CiO2S:]!sq&jQ9m!sq'iQ:\Q!s@+lQ49Q8jQ8_Q9k!#?}4+045Q1S!#3V$5p+040!#ce~!#ceK!#9_,1S!#9_,^!#:I,:^!#c$UNf0!,/[%!#c#$!ur$!x{3!$00/5!v;=O4!#yv'S:_!#yu3!#iI%g02DOS:`!#yw%9!#ywg4Q!#yw=3!#ywL6!#yw>:aQ7FO2S:b!#Y&$:bQ9V!#R9&!#kx':`Q:aQ7GO2S:c!sO&c!sO>IO2S:d!sO&d!sO>JO2S:e!sO&e!sO>KO2S:f!sO&f!#@%$!sO8LO2S:g!sO&g!sO=9HO2S:h!sO&hQ1\!sO;!uC$i!sO&i!yq+!sO5!uC$j!sO&j!sO'!#yF6S:keQ:keg02ESQ:!xn$9Mg02F\S:lQ1DO2S:mQ9PQ!s4$Q7FQ9VO4S:nQ5rQ!s@0G!s@&o!s@4I!s@&p!s@4J!s@&q!s@4KQ9`O4S:r!s@4L!s@&s!s@39HQ1\O4S:t!s@4IQ1SO4S:u!s@4J!s@&vQ4:Q:mO1S:w!{05S:xO2S:yeQ:yQ8j!~A%!w:&!{F,8!{F7Q3Yf0O8S:z!wV&z!wV&S:{!~_$!}v%!swO!$Cf$!s|%|!s|&|!s|+}!s|%S:~!t#TZ!sz$;0!sz%;0Q3c!sz$;1!sz&;2!szT_!sz%3!sz&!$>y$PO1S;4!t&%5!t&'6!t&T`!t&%!,[?%;!,[?&S;8!sz'9!szTo!sz%:!sz&:Q1OQ9TO1S;;!t&%<!t&'=!t&Tp!t&%>!t&&>!t~+?!sz'@!#y5$;AO2S;BO2S;CO2S;DO2S;EO!&%N$2G;S;F!t5$f0O2Q:{epB0124Q8jQ:~Q;EQ1DQ;F!tR$!sH%}!sH-;2Q;D!so%HS!tq$!sJ$;1!sJ/6Q;C!sJ%IZ!u8$!sJ%5!sJ/9Q;B!t8+BC!sH%8!sH/=Q;AQ1DQ5l!+'~$g02K!+3}%f0O3Q;;!$j]mN!tZ$;!#=W'!$jeA;;!$je2O3Q;<!u5/@!#[K%;Fg02LP!u/+2Q;?!sN'!$7z2!y&2g02McS;G!#<~%;!#<~g6Q!#<~=5!#<~L!zd8!#<~&;H!#4h$3S;I!zn&I!,I9+!#4e5;GQ;H!#4K,3S;!,X8%;J!s_GZ!sZ%!,TD%;K!#4'%!sZ@_!sZ%!,Si%;LQ!#3[$!sZ@`!sZ%!,PE%;M!tjGo!sZ%!,O~%;N!y~%!sZAp!sZ%!,Ln%;O!t61!#<{2S;PeQ;Peg02Nh!yD&:!yDh5!yD?4!yDM7!yD>Q!#<E13YQ1S!s=6!'sp%!sB8ZQ3c!s=6_Q;4!s=6`!sk9oQ;;!s=6p!sT%!#=q32S;QeS;RQ;QQ8jg02P1S;S!$Nt%9Q;HQ9Pg02Q9S;TQ1og02R?S;UQ!$}T$1OQ11Q!,ag%;VO3S;WQ1|O4S;XO4S;YQ1JQ!su3Q!sp$Q;UQ7!$wu$AO3S;Z!s^&[O4S;\!s^?ZQ4YO4S;]O4S;^!#8}%_O2S;`Q8j!zA&1xQ2?!$Im/6!$F_&;!&A0%;b!&Cx%S;c!s\$xQ;bQ;VO2!$v_+1;O1S;dO2S;eO2S;fg02SES;gQ2A!%$U$;h!#6M%2AO2S;i!tN&2BO2Q5m!#R^-S;!tk'!sQ%kQ49g02SmS;l!su%f1O3pB0000i2O2HapB012OS;mQ!sS$!sd'!u3$n!#M^,OS;oQ40Q42Q!th%36O2S;pQ!t]+3!,tT%1LQ37!#TQ0S;q!t,&!tU%36!tU,!tO'r!tO0!sh0!sF$s!tF&!uO%tQ;iQ;k!t>&7\!t>3u!t>02A!t>5v!t>0!sh0!sF$w!t>&6FO2S;x!u^,6F!u^+6G!tF3y!tF06F!tF5z!tF0!sh0!sF${!tF&58O2S;|!tF,58!tF+!&J6/!tF$}!tF058!tF5~!tF0!&Jx1OS<0g02TQS<1p!&|C'<2Q34Q;n!sZ'I!tD2<3Q<1Q!&|E&<!'Q,&5KO2!s\-L!s\35Q43Q47Q3~!&z+1<6!xl'!&|/'!s7'C!s1+5WO2S<7!sy18Q<1!}@0E!}@'<9!tl&:!sf&<9!tl/!}w2G!s]&!&<$/!t3';Q3~!#8Q%2rO2S<<Q5fQ!'Sf+sO2S<!#~V/S<>Q<!%:x%!tU&?Q5fQ;nQ6H!sO1@!#z&'!s%/Q1D!s%6!&H|76~O2S<A!$;6,!#s6&7r!#9b%!#g0K!#rH&!%#F07O2S<Bf7!#gJ,<CO4f7Q7u!#gL-@f7!#gQ+7Q7v!#C;%!#\HB!#fdU53!$vI3!$-B$^O2S<DQ:GO3!$vQ&!s?%fO2S<EQ!$vD%<F!#{;2!tT]!&I<'!$,p1S<G!t+`!#}5%!%$h$>!#^y+<H!#h&Z9!#u7W!$1v%!ve%4O2S<I!tY+JQ8!$+/_H!$9j:;O6S<KO7S<L!t&[:!t&;<O6S<M!$4-~<D!v@+N!tT;=O6S<O!tT\!t#=>O6S<PO7S<Q!uX~E!uX+R!tW;?O6S<!|rF!xQ/!~SLMQ4|O3S<!&Sy'<U!%$k+!#ojeLi2P4__x7!s4$P!s+$!$2b/i2Q4__p!%%M$Qi2R4__p!%%M$Ri2S4__p!%%M$Si2T4__p!sp%T!#8>M!#9V$!%#W&3!%#W$!$h1$S<!#dr$;n!$9I'S<W!s/%Q!$0f$7O2!#p]%JQ!$:6$3!$:6$4O2f!'IX-5Pf6O2f<!s7+!'>f$5!'>f%f>!s?-f:O2!-8?$!s7';O2S<XfB!s:%<X!-2p$!t#'!sD$YfA!#=]'1xf9!#GB%!#;O-!s+P!#rIB!%%\$P!s+$!$6J/!s+$Q!s+$R!s+$S!s+$T!#}''I!%%j'@Q5BQ5GQ5V!$<p&!%Q]$1S!sN$!#~Q-sap!'zE$!#?:0I!#?:-S<Zf3p+01`p+01hp+01lp+024p+025p+03Up+04D!'>x$OG!#Y1$i2U!'kN$3!#nl$Ui2V!s7&!&f[$Vi2W!s7&!$x6$Wi2X!s7&!$NR$Xi2Y!s7&!{i%Yi2Z!s7&!{t%Zi2[!s7&!$$X$[i2\!s7%4!#Za$\i2]!s7&!&Sa$]i2^!s7&!$5[$^i2_!s7&!tx%_i2`!s7&!tx%`i2a!s7&!tx%ai2b!s7&!tx%bi2c!s7&!tx%ci2d!s7&!tx%di2e!s7&!tx%ei2f!s7%5!tx%fQ5hQ!#NC&<[Q!&h{&!w_07!#DR'\Q!&i5+?Q<\!s^&]O2Q2q!s6'!$|u+S<^Q5l!sN,_!&Yw-Q2q!t408!t4+`!sU&!-S|%<a!#E</S<bQ5nQ!sL+cQ!&i@-!s{29!s{+d!sU&e!|h%<e!&i`/S<fQ5pQ!sL+g!&i^,!zd1:!sx+h!sR$!&i{,S<iQ5qQ!s?&S<j!sk-!te1;!sk+!&ky$Q<k!sk,l!vz$!s?%S<m!se6<!|81nQ1DQ!&nI+rO2S<o!&nL,r!&nL$<p!'DX&!sP&!x:&rQ!-;5&!sb&qO2Q2s!x5/rQ!&nG+!sI$s!#So&r!#4u%=!wF$s!s7$!vs,tQ!&n=+!s^$u!sM$r!%0h%!w{%r!t;$Q1KQ!,zQ$!sf-vQ!&n;+!sf$wQ<p!uM&<q!wA0xQ!&n<+!sQ$y!sQ,2s!s@%!sT,z!se$D!t@$DQ5h!#Mw2{!v],3!&r'%<|!'H7'!sS+!v`%3!{t$!sh2}O2Q5W!vc/~Q5l!sL2=0!#U_&C!vf&7Q1NQ5W!s7$!u~+=1Q5n!sa3!|&$!tk%!vi'3C!tA$Q1KQ!'K7$!si-3Q5p!si34Q<|!vl'}!vl/=5Q5!'L12=6!sT,5W!#Q1+!sZ+7!sk$!sC$1D!$Mu1!#=L?!#Ng93rO2S=8!%5u27h!$C&+!%O_&7kO3S=9!sQ07jQ60O3S=:!sT'!%QI&!%Q0'!$Ca'7o!$CV$=;!#bT1!$7zN8!$7S,8!$7w98!#P7/8O2S=<!s_/S==!sd%!sW%vf3Q<B!$&F%=>!#P$Y!&qbh!'|X&3=O1O2S=?!#O+&8;O7O8S=@!#GdC!tm:!&pPI<F!$9`,>Q=?!%Yw,S=A!#PJ_<E!$;[0=B!suC!$:m[<K!$:m=!s@;1Q<M!%O`%=C!tG[O!$3AA!vx$<DQ4O!&s<1O7S=D!tD[PQ:U!$GMK!#Kr'!#v>$VO2!%Sx%!$qf'<O3S=!#Mc'=F!#L/l!#L#$i2g4__x8!s4$g!#L54!#L,$!#K}$!#55K!&s},8O2f!#b2'S=GQ6!%2>08f3O2Q8MO2Q1xQ6Ef9!#9:,=H!$>>%7f5O3S=I!s5&5!#=b&A!#L4$!$>M,=JQ1Jf=!tO'xf5!$>L%6O2!$g#86!#L1$O2O2S=KQ1Jf!'mz$xf;!%Mu$=!#dE$O2S=MQ1JfBQ1Nf9f:O2S=N!#L#%xf7!#l,$;e!#L#Q!#KsNg!#Ky@!$?b$!$hD+Nf@!#Ai$=Of!$z4&4M!$@$BfAfEfFfLp!+PC%20p+029!$@-%D!yw$!$:u%i2h2r!#Ii$hi2i2q!s2%ii2j3H1!#I`$ji2k3H1!#I~$ki2l3H1!sM%li2m3H!+8Q%mi2n2H!#I,$ni2o2r!s>%oi2p2q!s2%pi2q2H!{I%qi2r2H!{[%ri2s2H!#JD$si2t2H!#Ja$ti2u2H!#J~$u!s+$!tG%C!s+$!u@%E!s+$F!s+$!#Ml$!-=f$!#QE'Q8TQ;HQ7OO2S=P!'6g'KQ1xQ=P!xc,O2S=Qeg02UBS=RQ;HQ;WO2S=SeQ1op-0g02VGS=T!#sQ&XO3g02VdS=U!#sr,g02WhS=V!sL-S=WO4Q!sy%=WO2!%|[,101S=XeQ;YeQ8jQ;\Q;_Q9;Q1DQ;a!|r$JQ7`!t{&<\Q2A!t{-Yi2v1z!~8$vS=Z!#tn+;aO2S=[!s]&;a!s],S=\!$wcS65Q7pO3S=]!#?F=A!$|M\55O7S=^!#7UY54!$lc0!sdQ69Q:3!#8;J!$}R%!%_F'=_!#7jW!#7D/S=`!#756JQ9|f3O2S=aQ1JQ5;!$ML$JQ1M!#6/$!#\#,3f4!#\#$5!#\#$=bO2S=c!#4t9!$uMCS=d!#X|'!+N{&S=e!$~]$!#RV$!$u[2[p+01dp+043!$X:0S=f!#G~4Q!#9f5!z91!#G?'!#G17=]!#FlB!%ndD!%n+D!%ls[8!'EH;!%k7<86Q89!#Ae&g!tG[;!+,F$=h!#Co\8<O7S=i!#A3N8@Q50O3S=jQ4QQ!#@x,k!#@tm!#@`5S=l!ylB8CQ8DQ1Jf8Q1JQ!%fm$8Gf!$2Y%S=mQ1Jf!+DX&3Q2VO!'{q%=nO2S=o!#?n$8KO2S=p!#6K%8N!$$6$=q!#>gH!#>[H!#>O5S=r!#>L1!%ey<!}H1f7p+01X!}O-!#>7$?!}P1sO4!#8l%1LO2S=tg02XES=uQ;aO1S=v!&|O%!#<41NO2S=w!sZ&x!#<7+w!#::0ye!#;7%;ZO2S=z!#<2%Q!#<,+[O3Q!#<$/Q!#;{+[O3S={!#;{+{!#;{4|eQ;\!#;{$^Q49!#;{2=!$2\$kQ1!+L2$2XfS=}!t<&:Q6T!-3]$2YfQ31Q2A!#V{$1S=~O4Q4Y!&P\$!z#$vS>0Q!%E1$=[Q=\O2S>1!t'/Q!s~+9Q6T!v\$Q3Z!sm&S>2O2S>3!#<d;!#5Z:7h!#5Q+7sO!&#::!#VP'<AO3S>4!#VP2=8O3S>!#V5'k!s]1m!#Vp$>6!#>2+7pO3S>7!#6a9!#6c~!#6c7!%y,D5!#>:C!%xmD!%w^D=_Q=kO7S>!#N|p!%ubK!#4z$!%tA$6BQ=nO2S>9!#Nd+6O2S>:!/3B$Jf=Q!#LF$J!#>g/6f7!#>g$!#i0$S>;O2S><!}z+><!#DW,>=O2S>>!#Lro!%%,28RQ=e!%t+@!#51B!%tu$!#564!~w$kQ>2!'Bhl50O!$LIA;k!&8$1>?g02ZFS>@!#5>+aQ3ZQ=fQ=s!ti%g02[Ug02\@S>A!$C&'3Z!w]&!#RB$!#9k$>Bg02\ZS>C!$B8%>Ag02]?S>!$gh%]_!$Ck+!s_&!%ax%!#Sg&Q3ZQ2A!s<&!s{%EO<!v=a!%?i$!v=E>B!v='S>F!'\k%IS>GQ1!#UD&<\g02^AS>HQ1<f0O2S>!$Ll%>I!#Lp%>D!,eg$>J!#=]%>Kp+02cf1g02^kS>!$xj&<`Q!sm%1O2S>MO2S>N!sp$M!sp$`Q>JO2S>OO2S>P!|;%!sG2!&Cz$O2S>Qg02_RS>RQ>NQ>P!sO31Df!$<<$4Q2AO1S>SO2S>TO2g02`;S>U!s]$NQ4Xp-0Q>!}Q$V!s1%Q>NO3eO3Q>C!~K'N!sv/!s4$!$Tj$`aQ1Nf1f0O2O1i2w1y!sJ$w!sP%S>VQ>MQ>M!xJ&>MO2Q>OQ>Tg02a?S>W!#3\51x!t:0!s19x!sS&!s~$g02ae!ta+bHQ1x!ta&4O2i2x1m!s]$xi2y1n!s1$yS>XQ<`Q<`!th&<`O!%u5&!s=$O3eQ>JQ>Sg02bl!{@&!s%%>!s%$!tf9:l!u`'Df0O1!#=D%4!{G&>EO<S>YOBO<O6f0O4S>ZQ>QQ;hQ;jQ;mQ!$F3+pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<2Q<3Q<4Q!$@='<6Q<8Q<<Q<>Q<?Q!$=H9!#_V>!s%%!#mk773O2S>[!#>,2!sC&!z\$\!#mv'!#>5'!#>L$]!#?23!#>5&7kO3S>^!#?@%!#>%-!tS94O2S>_!s:'x!t\4wO3S>`!%SP$>a!#>w@!#nJ5vf:!#m~/:O2S>bf9!&>z-!$?Z'=<!%3U-!#ns3<B!&?Z-f:Q7wO4O4S>c!$tpZ!#g#E!#g,&9}!$?=12<O2S>d!$?=&>eQ!&=P-!t&BRQ66!t&&>eQ50!%ZS,S>f!#OLC!t&?>dQ6;!$~e,>!#Q+C!$?<[<M!vxYd!x<$IQ:7!#jq$!%6G'Q<O!uy%h!#Ts{!th@!%81$!%Sy+>i!yQ^9}Q!&BD&!%7~'!#U}=<P!#U}%>j!uQw!%M4-<I!%M4-Q<!ua$k!tDZ!+^P<@O6S>lO7S>m!uH}>d!ws+n!tW;AO6S>o!$C|\!s|9BO6S>pQ8<!t#\>i!t&;CO6!s|/!tf:l!#3lG!&CL,>q!#LR-!#L\m!$A[$gi2z4__x!s^%zi2{5__x1!#=n${!s+$!#to<B012S!s+$Ti2|4__p!#uO$|S>r!#<eY!#so&!&$;$4O2Q!#M/$sf1O2!%+i%xQ>s!#D>,t!#tu%9f7O3S>uQ!$B/$!s]$v!#tm-31f5!$B2$!#tS'S>w!sd'Q!#u[';!#u[1>x!sg&5Pf9!#O0+xf9!#uc%!$B}$!#uc5:O2f!tv+y!#Oi+31f8!$C6&CO2S>z!#PK+7O2S>{fEO2S>|!s=,@O2S>}fG!#Pb$IQ1Nf?!s;%~O2S?0!tq,>O2S?1!/C>$JQ1Kf;!$D[$Nf<Q=L!tZ$?!$CT\!#PwT!#vk-z!s+${!#Q74!s+$!$Cr5!s+$|S?3f0Q5VQ!&Fm'K!$D%-GQ5T!$C~/+04K!%8AC!$D9+!#Ka$DO2S?!+gE$BfJp+01bp+01jp+01kp+01np!,>0%3Wp+04F!#RI$!$D2%M!#Pz,U!s+$V!s+$W!s+$!+g~$Y!s+$Z!s+$!}q%\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$ei2}3Hx!#N~$}O2i2~2Hx!}1$~!s+$4O8O4O4Q=tQ!#aq&=!z=$!#^e9=xO1Q!#_T/S?5e!#aH1;ZO4S?6!#as4]!#as=]O3S?7!#as'?7!#as3?8eQ;^e!$y4'g02cQ!ss/5rQ9M!sv%O2S?9Q;XQ5rQ?9Q;[!s/']Q4:Q?9!$qr&S?:O4S?;eQ?;Q6qQ9M!s%$NQ1!xS$<Q:lO2S?=Q?=Q9MQ!s7$p-0f0!sM+p-0f1g02dZS?>!&w/%9PQ1=Q:l!&8U%!&3a'A!$tJg<Q!$tJ=;!$tJL>!$tJ=f1!%co$O1f!#P2$301si311kn200112w000121130131i321a!s?%32!s?&2w12ypB0132S??Q9P!v[%Q9P!vV%!$rm$O4!&MP+S?@!wl$=!sS7NQ1LO4Q3!yq$A!x3$=O1S?BO3S?Cg02e_S?D!wF&5JQ5!#U<$]!+g,$?E!#YX'>!+0:+1S?Fp+01\!#QI%?FO2S?G!#\jf!&^m%}!#YSB!#[r,!#9?'!#\|1?HQ5h!$l3+?I!$Ll'!s;$!$LX'5I!+6g%!sP+J!$1I,?KQ5l!sB-L!$LR/?!%#[%?J!$L20?MQ5n!s\-N!$L3/!s\%KQ?J!$CK0?OQ5p!s\-P!+5z,I!$CF-?QQ5!u#/R!sO,?Jp!&>,%!sP%S!sa$D!t:$DQ5hQ!$K/->!$K//?T!$P-8?!$L<&?UQ!$P--?U!uk&Q2q!s3,!tI,VQ5l!s>'S?W!$P'>@!t1+X!sU&Y!vw&Y!vw2ZQ5nQ!sL+[!$P'>A!s{+!$QW%?]!w>&]!w>2^Q5pQ!sL+_!$P';B!sx+!$QT$!wZ0aQ5qQ!s?&S?b!$P';C!sk+c!sk%?c!sk,d!vw$!s?%S?e!se6D!wz1f!xE&!$t+&?g!x3,5K!{L-L!wn%!sN+h!wq/iQ5l!sA,j!{J1!%Ct%?h!wQ2kQ5n!s[,l!{I1h!w1&h!w12mQ5p!s[,n!{H-L!vl0oQ5!t{-p!{G-hQ5K!sN,q!s_$!s=$1DQ<oQ<rQ<sQ<tQ<uQ<vQ<wQ<xQ<yQ!$Oz1<{Q<~Q=0Q=1Q=2Q=3Q=4Q=5Q=6Q!$LX^!s%/!#\J1!#\?'!#]u'>\!#]_/64!#\n&0O2S?r!#]~'!&wS'!&v}47nQ!$LC2!#]q@1O2S?!s:'?r!s/&!$v-'!tX+=8O3S?t!s='!&w2&7r!+?f'!t:/!#^7H!s+&!%iu+>Q!/~?$O4f<!#][,2!#^g+<!#^9=!#_%-9O2f5!s2&<!sw&=<!&w7$!#^f&<!s1&>b!s}1O4O4S?u!$N<{<P!#QIA!#^y$wO2S?v!+@V3S?w!#SPC!th:!+?aJ!&$C$!$y,,3aO2S?x!$JH$!&`_0!+?}+TO3Q?v!$Nc-?y!tx[!$Qxl2=O2S?z!#bPG?z!w46{!w4~!w4$!#dq,?x!%q^$!#dq-5NO2S?|!#dq%!w?7RO3Q?z!w?0}!w?~!w?KSO2S?~!#^~-O8S@0!vm~!va&!$V4-?~!v6/@1!tLD!t&@|Q6;!&zS,@2!su`7y!%ji5<E!%wN1@3!#_xZ!#fCD!$XO'!#f@]7{!&==+7yO3S@4!#fNI!#IoF!#kh'@5Q>l!#f{%@6!v1w!z{%?!xL,7Q!#d>]>p!uVB|Q66!$~e,@8!#cRE!sw?<TQ!$~<+R!$~<$@9!#5NG!s[%@9!#8%$!sl+<T!su'!#8_$TQ4M!z['!#qA,@:!#d^~!$Z2%!$Nf${i335__x11pB0133i34!s5$2!s5$!%#Q$!$Z\c!#C9/m!#cU%Nf<!#Fl0@;!$Zh+31Q1xf:!$A9$!$,B+!+Oc'4O2f=!#H,,@<!$[i/=O2S@!t2$=!t22>!$[t2<!$42&!$sX&!t3,5!#e8%!t3+?!t30>O2fB!t$,@!t$+f>!sj,6O2f?!sj/A!sJ&=f;O3S@B!s5&;!sY'A!0AJ$!#f9,@CQ1JQ<Y!tH'xf;!#f2%<O!#f29<O2fFO!#f2$@DQ1JQ>}!0,c$JfJQ>~!sW,xf;!#W-$@E!v+$!s3&FO!$7&&@F!wF1!sN$Q31!u7$!tw/!t<&G!u_%!s+b!#el_33!s+$4!s8$!$]qA!#e`$!'wG'5TQ1NfN!#M&$@HQ>}f@fGfN!$^%&\!$^%EHfO!$^,$fMfSfTf[p+02<p+02?p+04W!$8l%L!#YA,>i352r3pB2135i362q!s2%6i373H2!s3%7i383H22!s3$8i393H!$\l$39i3:3H20!s3$:i3;3H19!s3$;i3<2r!sY%<i3=2q!s2%=i3>3H18!s3$>i3?3H17!s3$?i3@3H16!s3$@i3A3H15!s3$Ai3B3H14!s3$B!u-$!,h<$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!,hW$!+X_$r!s+$s!s+$!+Ua$!$_7N:Q!#cYC<!#cYg7!#cY>6!#cYL9!%_C>@I!'1$8O2S@JeQ!s&'6qQ?=Q??Q?AQ?B!$K$%<\Q1D!v+8f0!$Io%!$JW'@KQ!#bh&!#]r$VQ<\Q3ZQ>Jp+01^!$4o&JO2S@!+Z5&>!w@%IS@M!$JSD!'IT,!$H^~!$H^N!$H<f!'?`B!$Vj$!#{:'S@NO7S@O!#=Qm!$HgT8JQ!'=[$8OQ1KQ=qQ8PO2S@!s'$!'=/z!#6Q'9!#6Q,!$Gt<9!$Gt08p!&W$&\p!':D$!'<z8x!{\$LO2S@RQ=uQ<\O1S@SO6!~t?@IQ7N!#b0$2!|#+S@TeQ!s&'8a!|n%O2S@U!'2L%fjS@V!sz&@I!#lt%?@Q?CO3S@WO3S@XeQ@XQ4XQ4<!#li$@YQ@WO2S@ZQ1VQ@Yg02h0S@[Q1Gg02i7S@\Q7:Q4YQ5rQ1o!s/04:Q1o!#3W$S@]!s>$?Q9NO1Q8VQ9N!';G+!sP$!sA%O1O3S@^g02jPS@_Q1kQ9QQ:xg02k\S@`Q!#5\c8!#5\>7!#5\<O2Q?:O5S@aO7Q!vL%bdQ@bg02l<S@cp,2fxQ1GQ!v0%@]Q@^!u2%Q?:p+04>!u/b9!u/?8!u/=S@dQ6v!#7f,;!#7f8S@eQ6xQ1!,Dy%4<Q1ng02mGS@f!wr$qO1S@gQ5rQ9NQ6}!#rH$!s4,!#rN&!s9-Z!s40_!s40`!s40o!s4+9F!s/'D!sF-r!sF,G!s/&7N!s/'!'fv%!s4&V!s/'W!s/'U!so,75!tE/76!s},K!sT'H!sF-9!sT0:!s40;!s40<!s40=!s40>!s40?!tB,E!s/'C!sF-B!sT0C!s40D!s40EO1Q4:!|F%3!s$aS@h!'%^$nPS@ig02oV!%l4%3Z!&~m'@i!}U%jQ3XQ9JO1S@kQ!%nO$!&/\'!&/K'!&/:'!&/%'!&-p'!&-_'!&-N'!&-=':vQ!%q#5OQ12Q9UO1O1S@l!%q4<!sB8Z!s=9_!s=9`!s=9o!s=9p!s=9q!s=9r!s=86~!s=870!s=9!u\972!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!&6V6!s$cS@mQ5rQ;TQ;W!s/'Z!s/,4:Q;T!~+%n!sU%oQ4:!$1P%;TO2O1S@pQ@!~5$9MQ?=Q9NO2S@qQ9P!s4%Q?@!'vi+!~}$q!sw%rO9S@sQ8h!#?R%4XQ9Mg030\S@tQ4<!'J1$2S@uQ9PQ!s9,Q!s[$O4S@vO2Q1VQ@ug031eS@w!#<F+4Y!#<I%!#>[,Q!#>V$@d!#=:'xQ!'K@&8Q@vO3dQ4Zg032fS@yQ16f0O1Q16f1!,jY%VQ16f2O1f!&13$!#YK$>Hf3f2O2!s/%!#Wg%z!#E'$!sI,2f1!sI%2!'VG,6f3O1!sA$!#X{'{Q@z!sB&4O1!t$$!sB&g033Df2!tJ%f0n20!$6P&12!s-%0i3C2b!#]^$Ci3D2b!#]y$DpB012yS@|Q!uM4@!#V>$C!s+$DpB1!sO$}f0Q1<Q1mQ6TQ1kO1S@~!$cM&kO!$\%&>H!sK%!uO$Q1<Q@~O2O3d!$b6%HSA0f6!1/+&Q9;Q@YQ@W!s+$!#E6&!#Qn$?!#Qng:Q!#A/=9!#QnL<!#Qn>A!wE$i3E1l!vz$ESA2f1Q@[!z97xO7f0O6ON!+1e,Jg033hSA3QA1g034mSA4Q@sO1SA5!yl%JQ1!0}a%Q!0}\$361SA6g0379Q9Qg038AO2SA7QA!&^R%|O3SA!,u5$=Q1~!z'%SA9!'N_%!,Mp%SA:!#LY,!0+s$39DSA;!$<f%=QA1Q@sO4!+3O:!,Pu%4!,Pu$SA<!+3R'!'B<&!uJ$:HSA=!uJ&>O2O1g03;JSA?QA1!se$g03<QSA@!sJ&AO3!+3s%!#_9$!zm$3O!-f:-JQA3!yC&@!yCh;!yC?:!yCM=!yC@BQ!xC0!wj+!wa+B!wa'C!wa2Q!w\+>QAB!w\@@!w\&>!w\&D!w\5BQ!wO%QA?QAB!s|&!w=9!+9POB!tI&@!tI&E!+9S-r!+9:%SAF!+9=-A!+9=-?!ye&vp+04<O!+9=%>!+9=K=!#ee,!+9=9!-<i$AG!#6F&!w%%O2O2SAHO!+9C40!z/3B!z/h=!z/?<!z/M?!z/@I!z/=AGO3SAJ!y~<@QAI!y~5!xA-!yd+I!yd/I!sb&!yd3!va0C!vah>!va?=!vaM@!va@KQA5f1!va5!yg+!,Yt%SAL!vj<AQAK!}j@!,\t%4!,\t$SAM!|G-!w+&K!w+/K!s|&!w+1!}bPF!tA&D!tA&NQ!}N1E!}N/C!tk&!}N$@!}N'B!}NLA!}NEH!}N%O!}N7P!}N8!ye+E!yeh@!ye??!yeMB!ye@QQA5f3!ye51~f6f1O2QAOO3SAR!yb<D!uk&F!ukhA!uk?@!ukMC!uk@S!#3O5N!{I+4!{I'S!{I/S!uc%!{I4!vU47!$aK$!y[$!/vO%SAT!v^<E!v^&G!v^hB!v^?A!v^MD!v^@U!#3C?!/{P%4!/{P$SAV!vx+5!vx'U!vx/U!sS%!vx0!#3AOJ!t?&H!t?&W!#3A1I!#3A-!w;&!#3A$D!#3A&F!#3AKE!#3ADL!xd%!#3>4X!#=f8!yV19!yV-K!yV'Y!yV<H!yV&J!yVhE!yV?D!yVMG!yV@Z!}66W!y<+8!y<'Z!y</Z!uc%!y<2!v#-I!v#&K!v#hF!v#?E!v#MH!v#@[!|W@!0#L%4!0#L$SA\!vA+9!vA'[!vA/[!sS%!vA-!|UPN!t=&L!t=&]!|U2M!|U/!&-i$!|U&H!|U'J!|ULI!|UEP!|U;^!#<m8!xw'K!xw&M!xwhH!xw?G!xwMJ!xw@_!{x6]!x]+<!x]&!uN%N!uNhI!uN?H!uNMK!uN@`!z^/`p!yt$!z^0!zI9!0'%%4!0'%$SAa!v%+!'{]$qO1SAbg03=TSAc!x[&T!$8O$!$[=+J!$8O'L!#U=%>VSAdQ3Z!uw$!#6X$!-<D$O4SAf!%8R+!wM/!tJ2!wM+O!wMhJ!wM?I!wMML!wM@gQ@g!wM+g!vN%@jO3SAh!wPBP!wP&N!wP&i!v++>QAbQ!wC%N!wC6K!$`A&Aj!#~W$AkO1Q!wD+JO2SAlO3SA!-9w$O4!~F%ef0O1QAfg03?SSAnQ1DQA!,u+$!to9!,Vx%4!,Vx$SAo!to+?!to,O!$0K&!tN+K!xl%p!tK+012vf0QAjQ=uQAjO1SAqO6!xy1!us=AjO1Q!uF%r!vp'@|Q!#c0'rQAb!#c$&q!#c$2r!#c$'Ab!#c$/!#>S&!1`J$qQ1lg03?oSAs!s7%O2dO3QAbO3Q!++a$Ab!sV$!vH9S!vH&!1>a1Af0!u@&QQ!++y1N!x2&!vW/M!#gE$!vT,NSAt!#YF%!vN2!tJ-R!tJ&P!wl&u!tM+@!v;$!tN$P!tN3M!tN6L!x#%v!tQ'+03g!1$^J!ut&U!03k-4P!|H0!1$dFSAwg03@RSAx!05&I3HLbp,3HFS!tI0!u[$Q!tNP!v>0O!|r+y!s5$!wz$f0!'QT+!s%%!$sd3!+16I8@Q6;Q9=!$M7'!$5HJ!tI,!{N%9AQ9@O3pB!$422!+0E$Q!$3:/O!'Dq0Az!$:B>!+]V:!$gD+v!'Q5-!'lQ$!&\}O@!%D9-!'c{-SA{!$e3'!'Q#$!$dM+SA|!$;qB!'DRa!,{B$!'D9+A}!$UFv!'^m%XO2!$Vh/Q:2O7SA!%A1Z54Q:3O7SB!$^#C!'DD,!sr=!u8A!'=S$R!$T:+B1!$=[a!$=OFVQ1Df0f2O3SB!#8<%!'PJ-4!$N#-SB3O3SB!&#8&5Xf5!%7t$SB5Q1JQ6B!1w=$Jf:Q:Z!#Ld$8IQ1N!+Tp$O2SB6!#GK'!$>;T!$>/;Qp,!$>/%Z!$>/=QfPp!/Pm%22p!#?p$3HmcO<!$=z/N!#7JJ!#8Z%RQ6TQAy!#8H-N!#9p$!#7d+!#KT+Q!#5d$!#KT$!04O$!#7{SB7g03A\SB8!#MILW!#:u%!1O'$SB9!#MI1V!#MI-T!uN%!ts%Q!#MI&S!#MIK!1Nd,SB:!#ML:!1Nj9SB;!#ML2fCQB8!uYDV!uY&T!uY&!#vS+D!#pR+!uj/U!uj/S!ub$!uj&P!uj'R!uj9D!uj5Q!uj/=!uj21~fF!#X{,X!up;>!up'!yr&S!#?N2P!#<6&B?!z//OO2SB@O3SBAQ8j!v?;!,jo%4!,jo$SBB!v?+CQ1rQBA!v@4T!s;$!vA'!tP&!vA%OO1O4SBC!ur$O4SBD!vG7C!vG5!,jT,SBEO7SBF!y614!vD&!,jZ5SBGO2SBHO2SBIf2Q8jQBDQBH!uk$!1{=G!uL,!}T-BC!};RSBJO:SBK!ui$!$``$WQ1DQBCO2SBL!-sE+3SBM!sK$YQB!-Ds'SBN!s:$Z!s:0O!s:$[!s:+!vw%3SBP!t42!s?%!1WV$SBQ!s>$!1WY2!xU$f!tN$RO2Q1NQBR!'1l+!vn'0SBSO2SBTO2SBUO2SBVO2SBWO2SBXQ8j!#5`KBAQBJO;SB!1U3$}QBAO1SBZ!s4$~Q30!w='O3SB[Q2:QBA!/]D'B\O2SB]O2SB^f0!xB$ZQB]g03B6SB_!zp%BAp+03eg03CZSB`p!}h'SQB?QB@g03DeS!vS%S!+PC%!$bD%!|K,Q!|K+bQ!%jj0BbQ>DQ@`Q1@!|c,PO2SBcO2!$bA&SBdQAnQ:l!sO3QO2SBeO2Q:l!tD6S!tD+f!%Fh%!s3$gO2SBh!w`$g!tQ$f!%f;'O!#5O&yf0Q3Zg03EnSBi!t<,O6SBj!t96R!t9+k!%ij$!%k_'BkQ!%m;'Blp+03>f2Q!%m6$!tT3JO2SBmO2SBn!#=Y$!sG2!%Oa'BoQ>RQBhQBn!sk4!yn$pO2Q>U!sH$h!%l_%BhO!%l_&!s=$!%l_B>VQBgQBg!#QI%BgO2QBmQBpQ!%l3^>XQBfQBf!s|'f!#RG'!s=$!%kL'Q!%jT/BqQBo!%jT~!%jT+Q>rQ!%N33!-l}'!%N3:f!%N3SEO2SBrp!%N3$ep+02=p+02Ep+02Fp+02Ip+02Qp+042p+04a!%N3~!%N3@!s+$}O!&Ga$!%M~$!%N+%!#PT%=`Q!&<],!1hb&SBs!&<]+R!&<]225p!/a#%4M!&<]1BtQ9;Q:lQ3Z!~7$K!#3/'!}\%SBu!&4e%012ySBv!tU'lQ!&3uM!t`1fQ!#Es&!tg'!%}e6!tY&?!}a&w!&$3$Bxe!#4G%B@O2SByQ!#39'OO2SBzO6SB{O8!'ch$B[QB\g03G>SB|Q!$Db$!|Q$O2SB}Q!+PK$!#ad%1!+Q~%!s>-Q6ZQ2r!$Du$B!+bn$B~O3SC!#88$p!#7@+p+03aQBtQB{!vn02_QC0!vn-!/B1$ySC1g03HLSC2!tJ&QB~!ub%!'qW8!#S^'=]!&Gw\!&GX[69!&GX08AO!&FC\!uP2!&F,$6B!&F,$K!#NT$4_Q!&zk$!#MLE!'kK+Bs!{g@4M!+5511K!wC$B?O2SC3eQC3e!&6sS!,6W+0!%w:4!+&J6!&6F+5O3Q!,7i$!#XQ>!$lS~!$lS+!&DqD!$l1,@N!$k;~!$k;>!&B_'Nf7!,&T$SC!1ZW%!s%%f4f5O2SC5Q5Rf!'Gi'C6!&4U$1xf4Q2!yo7!#TIH!$k^A!#5\]!#5W$=!#5W2BwQ5!z\$7e!s5&3!uU$8eO7QByQBzO6O9QB[e!#D:+33!#C}1!/I~%O2O2g03IZSC9QBep+04UQ6TQBkO1SC:f1p+03b!&'a%!'-3$!#9p&B\eSC;!'<i%8jQBMQBW!$ut%!#H{'RO2!s6$!#Ya$!#J;,!sk$vp+04BQBLg03Jb!#N%;O6SC<!t1$NQBVQ!0'k,4SQ1xQ2H!&q`$C=!&4e+LO5SC>!sR81O!1^`$C!vc$@!sZ0!sW86\O2SCA!sO1!sL5MO2SCB!sL0!z#%C!s|+!#R:%T!w%$bO1QBcO3SCDQ!u12!sW,CDQ!tq;!sB$!td7!s?$!tW5O2SCEp+04>!u3,U!tH3SCF!uz0VQ!v@?VQ!v5<V!tQ7SCG!sf0W!t+3SCH!sG3!t/;W!t/5SCI!w13X!#VE2U!#nm5TO2O3SCJ!wM>J!wM>J!wM;J!wM;K!00',4Y!u{5L!u{0Z!u{=Z!u{7M!sd0[!sd3SCN!sD0!sg1SCO!vb3\!vb3Y!vb6X!vb%P!vb>P!vb>P!vb;P!vb;Q!vb/]!u[5R!sD,^!u[5SQ8j!u[0_!u[3\!#8w'T!u^/[O2SCUO3SCV!|J5W!uH-!|H4SCX!sE1!u$3Y!sB-!t~3ZO2SC!tJ$\g03L8SC]!uS&_!tU1QCTQCUf9!+&ea!,YR,!%D[E!%A^'8!xs$^!#l7&!+&LN7a!#Zd&xQ!-zC$GO2SC_!#8&%!+0c-!#<{&?f0Q6IQ2Dp+01NO3SCa!#;s-SCb!+,c{6AO7SCc!vCI!v=%C^!+8%$CdQ!&]x-!+,iUKf0Q!-ir$SCe!#@x%C!-&e,!&\B0!vL0H!vL/f!#?A21xQC=!%nu$Cg!sl$eSCh!#Ps7!/I,'!#Pp'^!#H/3Ap+02Jp+04Y!#Pp1Ci!#Pp5!}4/]!}4+j!#Q,+Ck!#Q,-Cl!#Q,W!tu1f]!#Rd&!t|'!#Q,<CT!#Q,$Cm!#Q,$Cn!#Q,&CUO2SCo!#Q,+!}`$pO6SCq!u_0!/sG$CgQCjO2!s1$kQC=O!#^4'SCrp+01IQ6P!#K<D!#K?4!'Z=+!#KH&=8O3SCs!#KK27hO3SC!%cL3!#KN'5vO3SCu!&C_'SCv!#KV+!tC;!&[]'>`Q5x!s]%w!%d85SCx!#}c77u!%ch-7!%ch=7w!sE/f3Q<CO4O4SCy!~0D!/}y[<T!-n[+!&BWIcQ4QQ!'PH'O7SC!,\L`:6!%Yn0C!%_zC!%Y'~!/#l'!%Y']4TQ!%XuK@5!&oD+C|!uNw!#:k$:6!v~+}Q8;O7SC!$%{Z<KQ@8O7SD!$%{,!z?V!#9$$!vP&U!%\U%:6!&J+&D1O!%X+LD1!&pv$D2Q4QQ!#=A+7SD3O!%W\t!#TzK1!06Y+Q!/:0$GO2SD4!-y}$!'kp%4^QD!+37$D5!#Pc%4f6O3SD6!s5&6Q!$'F'!2{,&!%T@&D!0P=$KQ5P!&{M'KQ!'28,!,#+$!%TG57!'Wo&O2SD8Q1JQ>{f<O2SD9Q1Jf>Q1Nf:f;O2SD:O2SD;!uA/Q1xf6!uD&<!#@[$D=!%TL01x!#W`$Q5Rf!'N8'D>O!%T|&D>!&_J$D?QD=!sC%@!#WR=!#W^TP!#Wd:!#>&$!0my'!%DD?_!#<G/Q2Df2f^p!%SG%2Bp+04Z!#<L%@SDA!#<O-!s+$B!#;d,T!#;d%m!#;d%SDBeQCoQCpO6O=Q8jQCXQC[Q!#G+-@!#G+45!#G+~!#G+<!$6P$C?!z5%C!#G4bC_!sr$SDD!#C\6Q!#Fs1DE!ukb!#FTPDC!#FT$DF!#FT\!#FC'DD!#FCCQ!#F48@!#F4$DG!#F4%DHQCiQ!#B\7DG!#B\/@!#B\,DI!#B\O!#@V,!#?`D!#>:D!#=ef!#;_D!#:kD!#:La!xx%!#:3I!#9}$!|2,7SDJ!#9}~!#9}ED5QD6QD7QD8QD9Q!#7t1D<!}C&K!zi-!#7R&D?QDK!#4^$L!#7G~112AQ!#6A=DG!#6A/!{I$SDM!#6A2YQCZ!#6A/A!#6A41!#6A~!#6AB6\!#6A$N!#6Ae6\O2SDO!#6AGP!#6A~!#6A4N!#6A%Q!#6AfO!#6AZA!#6A%R!#6A&S!#6A<R!#6A/A!#6A-T!#6A~!#6A~!#6A~!#6ARQ!#6ATN!#6A,U!#6A~!#6Af!}C%V!#6A9V!#4^$W!#6A~!#6ACR!#6A/!-BV$DX!#6A-!#68-B!#6840!#68~!#68<6NO3SDY!#60fMO2SDZ!#60G[!#60~!#604Y!#60%\!#60fZ!#60ZB!#60%]!#60&^!#60<]!#60/B!#60-_!#60~!#60~!#60~!#60R\!#60TY!#60,`!#60~!#60g!}C$a!#609a!#4M$b!#60~!#60C]!#60/!{I$SDc!#60,!$+[$i3F2N7pB013Fi3G2N6!s2$G!$,<$n211100001012!s/$0!$ET$Hi3H2N5!sR$H!sREI2N4!sR$I!sR=QBNeQ8jQBOQBUQ8j!$Mt$!$wo%2>O3SDd!$N0%!2zT&D!$/{+!sN&!$/~,5gO2O2Q!$/q,!$/i%49!$/i7Dd!$0q,2H!$0q1!tA%2!sy;8!sy9eeO4SDf!uM$PQBTg03MFSDgp+04S!$R},!$?I'4!,wq&:=Q!,@^0iO!,>x/SD!#rh&1!,@aa!#:m@a!#7zO!sY$dQ1KQ5e!#7d3!uD/C!uD3i!$B95!}''!xJ&;dO2SDjQBb!{>%Bu!sB,1OQ12Q!1|]$SDkO2SDl!#7|-m!#qwV!'MP'=8Q!#q%==8Q!#ph7!#8hN!&NND!#p9VcQ4!,H9-!xXF!$k}-Dn!#:'~!#:'~!#:'/!#kp%!'w5'dO!'w5%!#:>O!sl2DkO2!&D]-Do!#:Q~!#:QE!#k7$3f5O3SDp!|I&4!'$}%KQ5e!-8Q$SDq!#:v7f6!v7$!#:e-!s;$!u^$!s^$r!#:l~!#iZ+Bs!#iN@!$Io1!~\$fQp!1XM%!$Q%+4M!#iT&!#3n-!#;c&jQB?!#3K%wQ!#30$SDse!$BO';Q8jQBQQBSp!-t-&mO4SDtO!+s\+8jQBFQBGQ!'[N$!$j?'C!-8C$DuQ6[O3SDv!sD3]O2SDw!-8C$Dx!sD3`O2SDy!-8@$Dz!sD3cO2SD{!-8=$D|!sD3fO2SD}!-8:$D~!sD3iO2SE0!-87$E1!sD3lO2SE!-{-/SE3!sH0nO2SE4!-8-0E5O2SE6O2SE7O2SE8O2SE9O2SE:O2SE;O2!si0VO2SE<Q6TQBEO1SE=O3SE>Q8jQDvQE;!%/z%!$jU$U!/UE$1!-5M,[!$EA%NfrQDuf;Q6!-E{$oQ1zQ6!&1x$y!/[M,fO1Q1lO!-0<$yQ6VQ4:Q1y!$%/%E?!{B%!-20$DxQE:!tO3]!tO2^!tO+nQDwf;Q6]!tO-]Q!sy2zQE9!sy3`!sy2a!sy+jQDyf;Q6`!sy-`!sy3|QE8!sy3c!sy2d!sy+fQD{f;Q6c!sy-c!sy3~QE7!sy3f!sy2g!sy+bQD}f;Q6f!sy-f!sy2E1QE6!sy3i!sy2j!sy+^QE0f;Q6i!sy-i!sy33QE5!sy3l!sy2!zz,!t$&ZQE2f;Q6l!t$-l!t$/!sw2n!sw5!{Q'!sx&YQE4f;Q6n!sx-n!sx-O!,#a/g03NeQ1=QE!%D?0U!%?pgPQ!%?p=OQ!%?pKR!%?p=g03OCQ@h!}r$O2O1QE=f?Q6VO!'\5$=QE=!vh$E>Q!-@S'B=O1SE@!vi1QB:!vf,!sb'@!#3#'E@QE@O3eQ1~fD!t<$f0O6i3J1ApB213JO4QBFe!$va$f=f1g03PGf1QE?Q1{Q4Zf0O5O2i3K2HrpB013!#<?$1O4SEA!wW'i3L4HBT!&Ne$Li3M3HBT!s3$Mi3N3Hms!s3$NpB212H!s2%i3O4__rc!s4$O!t%$Ni3P4Hinv!s4$P!#LoDQ3Hf!td%Q!sSER2HR!sR$R!sRC!s+$3!sL'0!sL-124000i3S1e!u-$Si3T5Hacc!uW%Ti3U4Hac!uK%Ui3V4Hsok!s4$Vi3W3Hfb!s3$Wi3X3Hv!s3%Xi3Y5Hpin!sk%Yi3Z4Hsc!vl%Zi3[3Hs!sx%[i3\2C2!u<$\!&Ls$LQ6pO1!-Uj,!-{X%!-N6,RQ1|Q7SQ7VQ7WO4SEBQ!-zc+ECO3SEDQ!-z^4!-z>&7cQ7dQ!-rj0Q!#I\C!$<>'!$<04Cu!$`M3!'qH2kQ>a!$;\6EE!$`nM!06H97zO6SE!,bpC!&N_f!$g=<!#H&@TQ!&iF/EGO7SE!+n%]8<O7SEI!sg+!-gcX!s+$!$bi<!y/;8CQ!04]'EJ!'pj+8IQ1Kf5f7O2SEKO2SEL!$c'$8!s3$MQ!-e:r!$bK+!#G-;!-dpH!#Fu$!#F{%O:Q8WeQ!-`w2ECQ!-`9-!}&,!#V^+!|C55x!%C7,|O!%C#>b!{dZ8[O!&ox+!sJ;\O6!y/I!xQ']!xQ+Q1!%,a$xf!';d,Q8^O3!sI+!x+5f!/7u$!wH$!&5`$!#J{-LQ8`O1!-]d2EBO4eQ!-]T&Q!-]O9EDO3O4SENeQENQ!-]J$!-]:'EBQ8gO3SEO!-\t5EOO4SEPeQEPQ!-F3'9XQ9tQ!-:fB!{n3!xT3!,r]-|O3SEQ!xW4SER!$Iv1!%H4,!'/++:DO!+}lE!xU:=BO6SE!+PzZ81!%F|$E!,dMC!%F]D!t1;!#VBA<EQ!-z~/E!+Os-!-<]$O!%F[~!#Us%2!{B-SEVQ1JQ:!-t6$EWQ1JQ5=!#5:$XQ!+ra$Kf6!sD%Y!#S3$1LQC5O!$phX!#UB2!su$p+046O2SEZ!$Vx+!,na$!#5505!&]''bp+041!,d?0!{82!#8'5!{>3v!$R:+EQO!%PmI:O!-5X2!{J05!$R,+!/-^/!{\E!{@\:3!s@<!->7;:1Q!/%v&!#==\5!+GD\8;Q!{d0!-==$!#=va!&{e6!x}>!{v%4f3!{v-Q!-==$JQ:M!$JO13!,mA&O2!{~%5!+zz$f;Q1Kf7!+VB%1NQC5!-0t6!#>DN!&v$5f0QEZ!$^I'!|/-!%5'5!|87!#>A0!->DD!vM3!#8,3!s+&?!#7{%f1Q:EO4SE[!#8'Y!#67?7|Q6;!'pe+O6SE\!|;[2!s@<!+No$!{9\::!|a$!|]]!uyC!'s`-O7SE]!t9+54!#92m!|FAEVQ1Jf5!|'&31f2!'i;$1!%XI$O!$Sn'L!,+d$!'g~%!%XW'EYO2SE^Q1M!#96d!|%/!-@<'!|%+p!-:P'!{u%U!#gE&41!%X20!{aM!{DE!zVw3Q!-@8_87Q:!'siE!ye-!-@,$!ye~!ye7f6Q1Kf1!yi&!-@O/8Q1Kf3!-MM&E^!,}&%V!#?jf!yZ0!-@z&!yZU!-A3-!-<z7!-<@0!#@'D!#Mn$:A!%8~-!/J#+wQ!-;u'E_!#@DI!#@$,2!$kN8!#@Q+@!#Hu]!#7pE!1sV+!'@<C!-<9D!--n||!#|#/!#8%^!-:|/!-/N+!#@|m!#@sB0!#@s/!#J$$QB3O3Q!--x'Kf7!-PB'!%<&$4f!-dt'5!-jK$E`!}%>!#@lU!#X2$EZQ5U!}+$!-:_B!-/</+041!#X17!-:f6!-:10!#J<E!-:4&7kO3QE_!#J<<!-9;D!|8::QO6SEa!{GDS!{i~!{iA!-SL$!#Qh,b!{l`U!{l~!{l@:W!{c,:X!{Y/3!#@D%C4Q!{B~!-7XT!{B>!-2C1!-'o%Q!-$S%!,ij&Q;YQ!,g`$;cQ;f!%ZG~:Q<;!+E{@!wV3!}';?!#b8,!#;:'>`O!%~;Q7wf2Q!,2]%!,[n2!,2o,8!,2o'!}wC!,YED!#TlD!,Y2\;!s@;<JQ<K!#Ky^HQ<MO7SEc!sg[:Q!,VFF!,Ud[<NQ!,TtF!sd;R!#Vc0!x%;!ut,!,Tw6!$7/k!,/hBB012S!|JN1!%;a,6f3O2Q=bO2O2Q!,T;+!$|-$f5!#>;/KQ2n!+8I%f;!#O/+4!#O/$5!,T=$!#O/'5Pf7!,T71Q31f6!#O@&!,T?/<!'SP$Q1JQ@=!,T<&@=Q1Kf=!s|3<!+8}$!u=+f:!,TJb!#7JH!,/[M!s+$Sf0!,TAC!#c32!%g~'<Zf3fHp!,T'KH!#8:,!%gj~!%gj+fQ<[Q<^Q<_Q<bQ<cQ<fQ<gQ<iQ<jQ<lQ!,ML$!,M/$!'y%~!'y%-!#9$M!%9`'!'v~'!'xP4!#}`-!#MW'!,EvJ!,DYD!,C4D!,B0D!#95D!#D4D!,@\D!,?`^!#6HF!sd;S!#D%0!,?P2!#6`~!#6`_=GQ=HQ=I!#6;+=JQ=KQ!,=B'Kf;!+~3$Q1JfDQD!/z&%1xf8!,=IY!#4r|8R!#p|+MO2!%G>+!,=Xg!&^1$3HmcO!'Vd$!#F-%!s+$!'\L~!'\L@4Q=QeQ=SeQ!,:j<!,:>$=[Q!,9x0Q!#3|=!#Z$-7sO3SEd!#EvC?!&Dd-!/zZ0Ee!#b6C!#XUC!#zvf!$1&,!,98&!#a:`SEf!|q7!&AM$!#q//SEgQEWQEX!$09-!#gw%!#yi$6!#`}`SEh!/8X&!$'C'!+xQ6!,9$-:!u`$!$\L&Ei!#:K7Q!#3>4!$8,2!#:0?!,%H;!$8IM!$8,f!%r9D!,7e^EG!#95\M!+]z0!,7e-!$7vmB!#8}2SEj!xYE!$80$=mQ!,7;&1Kf6f8O2SEk!#8e$?!,%h$>=!#8Jo!#8>;SEl!#8;18!#8;-!,%Fg!$mG/SEm!+TK,=yeQ=zeQ!,5\<!,4b$>1Q!,4%0Q!|UD!,cF+0Q!+rh-!#`G77gQ?rO3SE!,c#&!+ta4>^!#7t+!$C#+!$eY>!}?~!}?-!,3_f!$AtD!$AU,!,3@y!|AA8HQ!,3+$>:Q!|9'<!|9&!,2:w!$AEE!{iN!'i@/Q!,21'>?Q!,0`3EiQEmQ!,,c$!,,%'Q!+~s~!+~sF!w_6!}2>!+}8+!|l'>[O!&-F3!+Gn,!}c+!+~W+hO3!+~TK5O2SEo!s:'!+~T4vO3SEp!$Dc%!}i?!+}2D!+{5D!#l,9>g!#tmD!#a'D!+yaf!+wXD!+v\D!+uz[>n!#mZ@>d!$OD/!#>E[>o!+uAa>p!sd-!+t8~!+6X2!#5l/B!#QL9B012TSEq!}cW>tQ>u!#Q[+>vQ>wQ>xQ>yQ>zQ!+q/$>}Q1Kf@!+s0%ErQ1JfH!+2`'?1fJO2Q!+pY~!+pYpSEs!&IF'!+pDf!+p:\!+1u-!&I,~!&I,1!+p,;?5eQ?6eQ!+nI2Q!+mX+!+,R%@Q?CQ!+h_1!+hT,!+hG&?GQ?HQ?IQ?KQ?LQ?MQ?NQ?OQ?PQ?QQ?RQ!+d#1?TQ?VQ?WQ?ZQ?[Q?^Q?_Q?aQ?bQ?dQ!+_O$!+_2$?gQ?iQ?jQ?kQ?lQ?mQ?nQ?oQ?pQ!+\[~!+\[:Q!|tA!s%%!#:N1!#:C'!+\a4!$X%'?s!#;]'!$a]@!+\MI!+]b'!+\K4!tB+<A!tB+!%w&/!+\?I!+ZAD!+XyD!+WID!+UWD!+StD!+RTD!+QPD!#=w9@2!#=wD!%-;D!+Mh[@!+YIB|Q4Q!%xI+!#<G^!+M8/!+K;~!+K;2pB0133p!+K%@!}YS@;Q@<Q@>Q@?Q@@Q@AQ@B!#;d+@CQ@DQErQ?0Q!+E{~!+E{j!#K~'!+E\~cOK!x;$!#f4,!-Hd$!-HY$!-HN$!-HC$!-H8$3:!s+$;!s+$<!s+$!sb$3!sb%?!s+$@!s+$!$vx$!+DV~!+DVH!+AwF!+ANC@LQ!+A40!z>6!$qlO!#V0~!#V0+!#UfO!+@=w!vK<!#Ud&ELQEMQ@!$ok~!$ok8!+?aH!$6D0:Q@RQ@SO6Q!+>u-!+>j$Q!+>F%!+>3&!'vD25!+>%01|Q4!+>%,EtQ@^Q!+;m+EudQEuQ!+;h3!sN%!+;h0!+:I$!+:#5Q!+9z%sO1SEvQ@hQ@jQ@kQ@mQ@oQ!+$x$@rO9SEwQEO!#D?%4XQ!+$23!sF$O4SExO!+$2%Q!+$,1!u6&!+#i-Ex!+#i$Q!'|#8!'y`6!sl'!'y`6QA3QA1QA4QEwO1SEy!'yV7QA6QA7QEy!#mZ$|O3SEzQ!'xz3Q!'xu0Ew!'Md2!'x[6QA=!tJ&{!'GD'!'xQ$QA@!s@&|!'xLIABQ!u80EzQ!'v4B!ts5!'ur7!tk-!'ur%!tc:!'UDD!'uX0t!'uX&E}O4Q!'stBAI!uW5J!uW<@!sV$!uW4!'qe7!uW-!'qe%!uW4!tR'KQEy!'od,EzQ!'oMB!tR5!'o37!tR-!'o3%!tR2!v{FNQ!vg%!'m5;AQQEy!'k4,EzQ!'jx?AS!u56!'hw7!u5-!'hw%!u54!t@+!'hZ>AU!t@6!'f?7!t@-!'f?%!t@0!vMFW!vM&!'dD;EzQ!'d#?AZ!t{6!'a~7!t{-!'a~%!t{2!'a~/A[!s~6!'_c7!s~-!'_c%!s~-!uyF]!uy&!']hCA_!ta6!'[g4A`!ta/!'Yf%!ta0!sf/!'YL2sO1SE~Q!'Xa+F0!'XaJAgQEv!tG%!'VP7!'SA/E~Q!'UL7F0Q!'UG:!'U,/E~Q!'Tg7!'T_@E~Q!'TJ8tQE!+8L'sO!'TJ1t!'TJ'E~!'TJ=sQ1lQ!'TE%s!'TE$E~!'TE'E~Q!'S&$t!'S&3!'Rh0tQ!'R71AwQ!'Ps~!'Ps:!'P^1!'NB0!#C}/!%:`4!#Wg1!$c>0!'N?B!'MND!$XvD!'LyD!'L$^!$XI]:3!$;F0!'KPk!w]5B2!#S/+B4Q!'Jg&!$X8$!+<E$:[Q!'JVf!#Hg%!'JAW!/hW0NQB7Q!'HLCB9!#62$!'FNO!'F40t!'F4+!'DJ,!'Ck4!'CQ0t!'CQ,!'A]3BKQ!'=r$BYQ!'<^/Q!'<Y1Q!'<T4Q!'<O/BdQBjQ!'9D+!'5u~!'5u2EqQ!#kUE!'5fN!'5\\!#kU~!#kU=!'5\9EfQ!$9-5!&}76!'5Q-!$9-0F1!%nN+!'5-'EjQ!$1_3RO2SF2!'5>f!%c@,!$1b/QBx!%b}'SF3!'4m/QB|Q!'3w:F1QF3!u<,C1Q!'3W=!#8v8Ed!#8J:!$A4~!$A4+!#Y8,!'3]$!#6z[!uX2!$@G$1!2VT'!0'X&Kf3Q!-RJO!#6]%!}>$!z%D4M!0Hh0Q!'3_8!$6WH!-R3,!1Ck-!$?p~!$?p`!#<W98;!$?NG!-PT,!'3i+!$?0y!wOA!$>|'1Jf;QEKO2Q=pQ@P!#=5]!$>cA!#3y$F2!#3i`!#3d'!&oz0C7eQ!'3:6!'224!'131C>QCCQ!',a&CFQ!'+C$CHQCIQCKf0QCLQ!'$S$CNQCOQCQf0QCRQ!&}K$CWQC\Q!&{ECCbQ!&th'!#8#8!&rg6!&t`-!#8#14!#5i,l!#8#=^!$B`H!&t5B+04Y!#7|7Cn!&0`'SF5!tc-!&s@7!zF6!~r5!#z0'!&$M'!-Ni4>6!&rk+F6!#{5;!sq+!$BX'Ep!&rk&F7!#zd5SF8!#3x'!&:nf!#xm9C{O6SF9!sdC!&$,f!#4^9C!2~#A!0Ok$!#xp,SF:!#5q\@8O7SF;!sg+!&lK~!z$?!&:v$!$UO'F<!&#2%1JQ>{!%,]$!-ui$F=!$Mi$D:O2SF>Q!&iX~!#m~E!&iCM?SF!#5p/!s+$BQ!&i$ZDEQDHQF4Q!~;/!&bw8!w99!|_r!|C~!|C-!{RE!{3/J!{3~!{3A!{#+F=QF>Q!&`u~Q!ym9!&`TYDPQDS!ym4T!ym~!ym~!ymzU!ym~!ymQW!ym~!ym9!&X$PD[QD^!yd4_!yd~!yd~!ydz`!yd~!ydQb!yd~!yd9!&O\4pB013Fp!&OPGp!&OJGp!&ODO!&M%,Q!&L|@DhQDi!#XT2!&IE0!w@9!$D\2!$bl&<AQ!#GX=<AQ!#G?7!|-N!{dE!&H#~!&H#+!|-Qo!|-~!|-?p!#jT+!&Eq'!|7&!&EH}!#EJE!&E?S!#T?0!&D|0!&Dg/!&4<+pB213L!s+$M!s+$!&3~/!s+$!&3v%p!&3nGp!&3gGp!&3ag!tl$S!s+$!&6?$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[p!&2o'n10212N12101021113S1112y!ux$!u~%1i3]3P1!&]4$]i3^3P!-Ox$3^i3_3P!,j@%_!ts+0!uA9i3`3P2!sm%`i3a2P!{0$3a!s_Eb3P2!&^P$b!&7^Dc3P18!sS$c!vV7!sS1d3P1!#7-$d!sSEe3P1!$Hz$e!sSEf2P!u%%f!u%Eg2P!v6%g!s~C!sFL!vj62!t:$h6AP_Fb!yJ%hi3i!s6%F!s6$ii3j!s6%!yR%ji3k4BFBd!s4$ki3l3BFB!s3$li3m4RFBs!u/$mi3n3RFB!s3$n!v<Eo4H!sa'o!v>Ep3H!t%&p!t%Eq3A!/r&$3q!t$Er3A!/re$3r!sSEs3A!4<Z$3s!tUEt3A!4==$3t!sSEu3A!4=x$3u!sSEv4HA!v,&v!sTEw4Himg!sT$w!sTEx3H3!u+%x!sS?!ya%y4Hsa'!x|$yi3z3Ht!&@t$zi3{2H!s2%{i3|3Htm!s3$|i3}4Htt!sZ%}i3~4HS8!s4%~i404HRS!z%$40i414HRF5!s4$1i424HRS!s4%2i434HA!sB&3i445HAS5!sm$44i454HA!sQ&5i462B!{B$46i472B!{^$47i485AP_FP!s5$8i49!s5$!sD%9i4:5AP_S!sD%:i4;3HfPpB014;i4<3HfS!s3$<!|}?!vo$4=2_H!sR$=!sRE>3HFf!sS$>!sSE?4Hsp'!sT$?!~TD4@3Cmc!sS$@i4A5Cstat!s5$A!t8EB4Cop!sT%B!yXD4C3Chm!sS$C!sSED3Chl!sS$D!sSEE3CBC!sS$E!sSEF3CD!wx%F!~7D4G3CH!sS%!&q$D4H3CDL!sS$!#74Ci4I3CF!u&%I!sS=i4J1C!z%$Ji4K3_H!~i$4Ki4L2M!tf%L!t9EM2M!zT%M!sREN3_H!s3$4N!sSC!sL$=!syEO3HT!v5%O!sSEP3Har!sS$P!tNG3[!w]=i4Q2a!{N$4Q!tz%i4R2HD!s2$R!tYES4HPB!|V%S!sTET3HS!sS%T!x>?U3HL!#4>$Ui4V2MF!sY$Vi4W3HAG!s3$W!sf+!}/<X3HR!yS%X!sSEY2HB!sR$Y!vJ+!sR4i4Z3HSZ!tg$Zi4[3Rn!~s%[i4\3L!s3&\!u}E]3HN!th%]!sSE^3MF!zX%^i4_3M!#:Z$4_!s`C!t$E`3HN!t$%`!sSEa2La!sR$a!sREb2H!uU%b!sR?!#6Y$c2Hv!sR$ci4d2Hn!s2$di4e2HW!s2$ei4f2HZ!s2$fi4g2H!xp%gi4h1!sa%h!tG$yi4i2!wK&ipB01!#<y$2xi4j2m!~s%ji4k4regs!s4$ko").
Qed.

(* ---------------- the bi_reverse loop (U's r_loop) ---------------- *)
Lemma r_loopA : forall k regs m n len code res,
  RREGS regs FBa mc n len code res -> 0 <= n <= mc -> 1 <= len <= 15 -> len = Z.of_nat k ->
  0 <= code < 65536 -> 0 <= res < 2 ^ (16 - len) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x18cc)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_build_tree + 0x18e4)) : word) m s6a_rom)
    /\ WREGS R FBa mc n (brl code res len)
    /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r).
Proof.
  induction k as [|k IH]; intros regs m n len code res HRg Hn Hl Hk Hc Hr; [lia|].
  assert (Hp : 2 ^ (16 - len) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Hr' : 0 <= res < 65536) by (change 65536 with (2 * 2 ^ 15); lia).
  assert (Hv : 0 <= Z.lor (code mod 2 ^ 1) res < 2 ^ (16 - len)).
  { apply lor_bit_bound; [lia | exact Hr |]. apply (Z.le_lt_trans _ (2 ^ 0)); [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (Hv31 : Z.lor (code mod 2 ^ 1) res < 2 ^ 31).
  { apply (Z.lt_le_trans _ (2 ^ (16 - len))); [lia|]. apply Z.pow_le_mono_r; lia. }
  pose proof (c_rA regs m n len code res HRg Hn Hl Hc Hr') as HB. cbv zeta in HB.
  set (v := Z.lor (code mod 2 ^ 1) res) in *.
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HW1 & Hfr1). rewrite C1. rewrite brl_last by (subst v; lia).
    exists R1. split; [exact Hms1|]. split; [exact HW1 | exact Hfr1].
  - destruct HB as (R1 & Hms1 & HR1 & Hfr1).
    rewrite brl_step by (subst v; lia). fold v.
    destruct (IH R1 m n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1) HR1 Hn ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HW2 & Hfr2).
    { change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    { replace (16 - (len - 1)) with (16 - len + 1) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
    exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HW2|].
    intros r Hr0. rewrite (Hfr2 r Hr0). exact (Hfr1 r Hr0).
Qed.

(* ---------------- the loop (U's loop_run) ---------------- *)
Lemma loop2_WIA : forall f a nc n,
  gen_codes_loop2 (Datatypes.S f) (WI a) t nc MC n =
    if n <=? MC then
      let len := arr_get DL n in
      if len =? 0 then gen_codes_loop2 f (WI a) t nc MC (n + 1)
      else
        let ncv := arr_get nc len in
        gen_codes_loop2 f (WI (arr_set a n (wrap16 (bi_reverse ncv len)))) t
                        (arr_set nc len (wrap16 (ncv + 1))) MC (n + 1)
    else WI a.
Proof.
  intros. cbn [gen_codes_loop2]. rewrite bt_Len.
  destruct (n <=? MC); [|reflexivity]. cbv zeta.
  destruct (arr_get DL n =? 0); [reflexivity|]. unfold set_Code. rewrite bt_set_Freq. reflexivity.
Qed.

Lemma loop_runA : forall f n regs m1 m a nc,
  MC = mc -> GI9 m1 m a nc -> shz0 s6a_segs m1 S dsl_SIZE -> HREGS regs FBa mc n -> 0 <= n <= mc ->
  (Z.to_nat (mc - n) < f)%nat ->
  exists R m' a' nc',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x187c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m' s6a_rom)
    /\ gen_codes_loop2 f (WI a) t nc MC n = WI a'
    /\ GI9 m1 m' a' nc' /\ GCB R FBa mc
    /\ (forall r : reg, reg_in r CLOBG9 = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros n regs m1 m a nc HMC HG HZ HRn Hn Hf; [lia|].
  rewrite loop2_WIA. replace (n <=? MC) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  pose proof (c_hA regs m1 m a nc n HG HZ Hn HRn) as HB. cbv zeta in HB.
  pose proof (Hlen n Hn) as Ln.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HH1 & Hfr1).
    destruct (Z.eqb_spec n mc) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R1, m, a, nc. split; [exact Hms1|]. split; [reflexivity|].
      split; [exact HG|]. split; [exact (proj1 HH1) | exact Hfr1].
    + destruct (IH (n + 1) R1 m1 m a nc HMC HG HZ HH1 ltac:(lia) ltac:(lia))
        as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & HC2 & Hfr2).
      exists R2, m2, a2, nc2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact E2|]. split; [exact HG2|]. split; [exact HC2|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - destruct HB as (R1 & m1' & Hms1 & HG1 & HR1 & Hfr1).
    set (len := arr_get DL n) in *.
    pose proof HG as (_ & _ & _ & _ & (_ & Lnc & Rnc)).
    pose proof (Rnc len ltac:(lia)) as Hncv.
    destruct (r_loopA (Z.to_nat len) R1 m1' n len (arr_get nc len) 0 HR1 Hn ltac:(lia) ltac:(lia) Hncv
                ltac:(split; [lia | apply Z.pow_pos_nonneg; lia])) as (R2 & Hms2 & HW2 & Hfr2).
    assert (Hbr : 0 <= brl (arr_get nc len) 0 len < 65536).
    { pose proof (brl_bound (Z.to_nat len) (arr_get nc len) 0) as B. cbv zeta in B.
      rewrite Z2Nat.id in B by lia. change (2 ^ 16) with 65536 in B.
      apply B; [lia | lia |]. split; [lia|]. apply Z.pow_pos_nonneg; lia. }
    rewrite <- bi_reverse_brl in HW2, Hbr by lia.
    destruct (c_wA R2 m1 m1' a _ n _ HG1 HZ HW2 Hn Hbr) as (R3 & m3 & Hms3 & HG3 & HH3 & Hfr3).
    destruct (Z.eqb_spec n mc) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R3, m3, (arr_set a mc (wrap16 (bi_reverse (arr_get nc len) len))),
        (arr_set nc len (wrap16 (arr_get nc len + 1))).
      split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [reflexivity|]. split; [exact HG3|]. split; [exact (proj1 HH3)|].
      intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (IH (n + 1) R3 m1 m3 _ _ HMC HG3 HZ HH3 ltac:(lia) ltac:(lia))
        as (R4 & m4 & a4 & nc4 & Hms4 & E4 & HG4 & HC4 & Hfr4).
      exists R4, m4, a4, nc4.
      split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
              eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
      split; [exact E4|]. split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End GC.
End Walk.
End FXG.
