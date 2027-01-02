(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 14b00f9c755fcfc5877e45beee92adec *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 17: gen_bitlen's overflow fix-up, phase 2
   (+0x14e4 .. +0x1624; U's BuildTree6u_9): for bits = max_length down to 1, walk the heap down taking bl_count[bits]
   codes of max_code or less, set each one's Len to bits and fix opt_len; the blocks and their composition against
   GenBitlenModel's gen_bitlen_loop3 / loop3i. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BtA_17 () := KReplay.lz_vm "#$NfC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z00C?!t:T4D17b3DUA3Tr23D6A6BtA_173FXG4Walk2H23GI2!u_25Logic3and00C<!tDe5!tD$2CI!vMf>BuildTreeM!v\$bt_updC56Stdlib6ZArith6BinInt1Z2le!z4>Z01!s`>t!t}f9!tx+5tsize!yGm7arr_get!uU@!xH92eq!zyo!tX$len!vi<3pow!y^g!z|%04LOCG!svm63H1O!vF:x00I9!t7ULibA5ExecF7mstepsF!|Wi6Segs6a8s6a_segsC8!x2UPropExec4mkstK!#5[C!#6p,!v8-4True01!uJn7s6a_romC>!#5<uO3!{Tf<DeflateState=sd_max_length!#8w;4bool00C!yZU2E19SymEx2Tac6reg_inK!t5<list!#;>-!sF81K!tuA2!ye`getr!u^Y7BitsLib2BR!ygg;TreesRodA6a@trees_rod_clearA!tpY6MemRel9!s7$_out!#;\mGB!tb`6mappe!#;G<3sub!t|m:BT_FRAME6a!}_w:LOCG_keep3!v3`4cell!v1=add!{q<3na!|X?!sE$1!tkY8!zW'3EXP!wZg:!sw'6a3R6a!ug=div!u%Y<!#BL'Lib7dsc_off!yel34LOC3!#3;`3BRH!wUZDSLayout8dsl_SIZE!snb=p_pending_buf!#?88or!#8\Z!{A&;sub_franges!x_<6modulo!yzmApi6a:call_frameC!#AK_3rng!#3Ev9ml_!v8$A!#>,U!t+&6U=!{Z+6u_1;elems!s}%!#?'r8sd_!t,$!#FKpC!ywY:!#?U$Expr2zw!#3S<mul!#K:?3!#MMo4toff!t>,5Lists7ListDef6Forall02I!|aY!uh%8sidecond!}Q\!sn'c_denot!#Cub3mkEC!#9x;app!#D~cNoVals!|4m3stF!uldF0'K!x6i1K!#]+?5Instr;branch_!sX&!|Bc4expr02!snj1!v$j5!t^j3C4!~n&9micromega9SatDivModCZ_mod_nonneg!s,&I!#PF<0I!ss5:ZM!s1';!#3x$!t{$!#_k=!#LC$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{;%!t|D5!sJF4K!uHL!tA77EnvRing5PE!zg%!stC3Op203!spE!#Qu=!v>$!uvG3!sj<!#f1&2!slF7!uJI1!x^<8B!sq&!sH6!{O-CZ!sT$Checker_sound!#Ye72eq!#TlC1!t:A=!t:0!sR6!{}&4f!zh5!tS%5False00C!sC73!#;=[!#?]-ed!#GB_<cell_read_at!tu88eq_ind_r!#Ga<of_nat!sF<9mod_small!{8E!{[F!z%J5!#Z9^3rdn!{~D1!#r#:?!s<26BvBase=bytes_le_to_Z!#C#B1!#B7_9scs!#B8h=!t^%_of_rev!|z83and!t~[!t7,7pins_ok!#8B<prod!#h+W!#=560K!t6A!#6:6!#<`:2!zQD5Psatz06!sOK2!tLN!tx7!#=H+3!sD@1!t_K5!sOK7!}xE5!sIE4!#4:+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#4_;;le_preorder!zL<:comparison!yb>!sL/2!#8<dvv!|tc8vb_goals!uO<3nat!#uBg;LmatchModel8pb!#Ug%!u6X7TreeMem8hv!#VVk!tm0w!tm'!y&;=mod_pos_bound!#p&vextra_bit!#Psm8stree_dl!z9d3vf!#80c8f!z:&!#8ycrg!so$!#Wj_6regi!}s$!slg!#=E`7flat_ok!#Wi<snd!t0`6sok!t/@fs!#>ic8!w]&!xNW!#cr,6acc_in!ska<rng_acc_litZ!#3{Y!uO%F7accs_ok!sla8run_accs!$3[y5btCq!#{}c;entry_state!yB<6!#}Y$!v-a<symexF!#O%%!{A_9sym!u$%!#]&k:!#3``s!vd$!#F%Z!uM5!#e;`3run!$;-=N00C!$-R?;bv_unsigned!sPA5bv_eq!#5``reg!|{]!wG+_reg!#9]dchang!#ShZ!sn-sr_pins!uJ`5sr_i!#8Rainv!vyc4s_pc!sh`9mem!#QQ^!v-+_log!zNA4BvWf!#[e9x01!#X>;tra!wtb6sr_ge!#<@c:!$44$_sub!#sd<eqb!$7ixB!tB<8eqb_spec!#Jd;7reflect!$A+n8arr_make!#84i;!#<y~2".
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
            first [ eapply bc_readA; [eassumption | lia | lia | lia]
                  | bt_vfix; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.



Local Abbreviation H1O := (BtA_16.H1O S sa t).

(* the phase's constant registers: &bl_count, the tree, max_code, &opt_len, the shadow base, sa, &heap[-1] (twice),
   &opt_len's shadow byte *)
Definition OB (R : bvmap 5 word) (MC : Z) : Prop :=
  getr R 24 = zw (S + 2976) /\ getr R 23 = zw T /\ getr R 25 = zw MC /\ getr R 20 = zw (S + 5912)
  /\ getr R 26 = zw 2147450880 /\ getr R 9 = zw sa /\ getr R 14 = zw (S + 3004) /\ getr R 12 = zw (S + 3004)
  /\ getr R 15 = zw ((S + 5912) / 2 ^ 3 + 2147450880).
(* the level's head, +0x1514: bits, h *)
Definition O3 (R : bvmap 5 word) (MC bits h : Z) : Prop := OB R MC /\ getr R 22 = zw bits /\ getr R 13 = zw h.
(* the walk's head, +0x1550: n codes left at this level, &heap[h - 1] (twice) *)
Definition I3 (R : bvmap 5 word) (MC bits n h : Z) : Prop :=
  O3 R MC bits h /\ getr R 16 = zw n /\ getr R 10 = zw (S + 3004 + 4 * h) /\ getr R 11 = zw (S + 3004 + 4 * h).

Definition OBP : list (Z * expr) :=
  [(24, EAdd (EVar 32) (ELit 2976)); (23, EVar 33); (25, EVar 37); (20, EAdd (EVar 32) (ELit 5912));
   (26, ELit 2147450880); (9, EVar 34); (14, EAdd (EVar 32) (ELit 3004)); (12, EAdd (EVar 32) (ELit 3004));
   (15, EAdd (EShr (EAdd (EVar 32) (ELit 5912)) 3) (ELit 2147450880))].
Definition O3P : list (Z * expr) := OBP ++ [(22, EVar 38); (13, EVar 36)].
Definition I3P : list (Z * expr) :=
  O3P ++ [(16, EVar 39); (10, EAdd (EAdd (EVar 32) (ELit 3004)) (EShl (EVar 36) 2));
          (11, EAdd (EAdd (EVar 32) (ELit 3004)) (EShl (EVar 36) 2))].
(* EVar 32 S, 33 T, 34 sa, 35 max_length, 36 h, 37 max_code, 38 bits, 39 n, 40 opt_len *)
Definition VBq : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 16); (36%nat, 600); (37%nat, 600); (38%nat, 16);
   (39%nat, 65536); (40%nat, 2 ^ 64)].

Local Ltac oregs HR Hfr := unfold I3, O3, OB; bt_regs_of HR Hfr.
(* a block's end when the invariant carries the arrays' ranges too (U's blk_finG) *)
Local Ltac blk_finG Hms HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [bt_ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.
Local Ltac oclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => first [ f_equal; bt_nf; rewrite ?(szwrap_small 32) by lia; first [lia | f_equal; f_equal; lia]
                  | apply bv_eq; vm_compute; reflexivity ]
  end.

Section H2.
Variables (FC HP : arr) (HL HM : Z) (DP BC : arr) (SL MC : Z) (Fv FBa mc : Z).
Local Abbreviation W DL OL := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LHP : arr_len HP = 573.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.
Hypothesis LBC : arr_len BC = 16.

(* the phase's invariant *)
Definition GI2 (m1 m : word -> option byte) (DL : arr) (OL : Z) : Prop :=
  CI m1 m (W DL OL) /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) /\ arr_len DL = tsize t
  /\ 0 <= OL < 2 ^ 64.

(* ---------------- the entry, +0x14e4 .. +0x1514: the walk's pointers, h = 573, bits = max_length ---------------- *)
Definition QO : Z := (addr! (AddrA.f_build_tree + 0x1514)).
Definition btCq0 : cfg := CFG FB [] [EVar 1%nat] [QO] [].

Lemma q2_entryA : forall regs m1 m DL OL ovf,
  GI2 m1 m DL OL -> LOCG m1 Fv FBa mc -> 0 <= FBa < 2 ^ 63 -> H1O regs MC FBa ovf ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x14e4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1514)) : word) m s6a_rom)
    /\ O3 R MC ML 573
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BtA_17 ()) [] "#,1^p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1pB1000S1AQ1Ag003ng005<S1BQ1Bg005Zf4f3f2f1O4g0075S1Cg007PS1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf5f4g008]S1Ep,2dsp,1tp,2FCf3p,2HPp,2HLp,2HMp,2DPp,2BCf2p,2SLp,2MCO<O9Q1CQ1BQ!tB$:6S1Fg00:RS1Gf0O2S1Hg00;0S1If0g00;LS1Jp,1tO1O2O2S1K!se$FQ1Gg00<_S1LQ1Bf5f1O3S1MO2Q1IQ1Mg00>1S1N!w+7!s%/!vu$OO1S1PO1!s$1S1QO1S1RO2O2!vo%i201ipB1120!u4%>OS1S!vr%>iS1TQ1Bf3O2Q!u$+3!t{+f!u3$UQ1If2g00@;S1VQ!tn&!xe&W!s6$!t`$XO2S1YO2!s$%g00@XS1Z!wW%2sap,1tf6p,2Fvp,3FBap,2mcO7!t<+!s<%!v'$!s1%Q1VQ!t/&1!s%1!tK&[O1S1\!s2%]O1O2S1^!w7%_g00AhS1`!tM19!x>$!t+%f4O7g00C7S1aQ1>!s%$Cg00CQS1bg00DYS1cp,3RNGg00EmS1dp,2fxf;g00FnS1eQ1<Q!wt01!s+'!s%22!s+4!|h$fO1S1g!x#'h!x:3!s$,S1ig00GQS1jO3S1kf9g00GmS1lO5Q!te'0Q!t`91!yV4!s>%!t>+S1m!tA7nQ!t<%of9Q1lO5O4!v>%I@S1pf0!vh$g00JWS1q!yP%!wp'!uz2!~s$r!t#,s!s,%tO4S1u!~f$5O1S1vQ1Sg00L5S1wg00LUS1x!|\$M\S1yQ1v!uV$5!uV'!v`$zO1!tt&{Q!sJ6!tW%!yC&|O1S1}!sW+~!sW41Q!sJ$20!sJ'21!s{7[O1S22O1S23!sM&4!sM4\O1S25!sE&6g00N<S27Q1vO1O3!s$'S28!|5$N\S29O3S2:Q1S!#5y$O<S2;f2f1O2S2<Q2;f=f1O2O3!~2'11r!~2$1O2O2i221RpB012!~T+!s+/f0Q!#5yC7f6Q!#5t35!#5t<4!#5t8!#5>+Q!#59$8f1O3S2=!#59$2=Q!#4I-!#4D'!un$BQ!#4:$6!#4:95!sj$f5Q!#3j+!tE<9!tE%>!tE&>!tEF7!tE:!t]$If6!tE+Q!#5&2:!#5&6_Q!#4&2=!#4&-8O7Q!#3},Q1bQ!#3s&!~/+?Q1kf=Q!~C3o!s:&!}F$Q1uQ1vQ!yQ'Q!yC%A!yC/!y>,!y9A!vf7;!vf%?!vf&?!vfF:!vf:9!vf%9!vf-!s_1;!s_:!sw$If:!s_&!wE4>!wEIA!wE/<!wEFCQ1kfA!wE6A!wECE!wEW!v$-=!v$:!|T%f=!v$;A!v$ID!v$/?O7f<!~~EDfC!~~5B!~~=A!~~4g00P=S2@Q1cQ!#@q5!#;f1!#9<4}O1S2A!#:A/2B!s,%CO!#:[22D!t2:1Q!sT7E!t`=!s/$!t7%!s^5F!vT<fD!vM5C!vM=B!vM0;!vM%Q>S2GfDO1!s5%R_S2Hg00SfS2Ip,1SO1fEfDO3g00U3S2JfDg00V7S2K!wz$g00VTS2LO2S2MQ2LO3!yK%!{]BHQ1kfF!{]6F!{]CJ!{]Af0Q!xl%2DQ2EQ!v[?F!v[5E!v[=D!v[4Q2GfG!vV$Q2HQ!vL+HfGO3Q2JfGQ!v00!sV$H!sV5IfH!sV%H!sV,!v^DLQ1kfJ!v^6J!v^CN!v^EGfJ!tu5LfK!tu%K!tu/!sJ1MfL!sJ%L!sJ'!u?DPQ1kfN!u?6N!u?CR!u?E!ti-OfN!ti%O!ti'g00WifQfP!#4~2f1f?O7!#5N3P!#Js7g00YHS2NQ1cfQg00ZJS2O!s[$!~L1\!~-,PO2S2!sR$gS2RQ!s%7g00[FS2S!sW%TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2ZQ2Op,1S!#L06]!#3N-[O1S2\O2S2]O5!x%$!u+%Q!u#8!#4J$7O1S2^O1S2_!sk%`O1S2aO1S2bO2S2cQ2!vE$!swF1Q!so%d!t`,eO2S2fQ!u91!#5w<1fO1S2gO1S2hO1S2iO1S2jO!#6,-2S2k!tZ=O!sH%lQ2Zg00[eg00\hp,1tO2S2m!s^:XO2S2n!u^$2Fv!u_B22!uP%o!t8%p!uR%g00^;S2q!#Q#6!#JV$2rO2S2sO2!uy7!s%A!xa12[!v-0!s$@S2!uo$u!x'C!#PK%O2S2v!uG%Q2q!wy&g00^X!#?'%2S2wQ!u;$!t#%x!y+F}O1S2yO1S2z!t2'{!t2/Q2w!sW$9O1S2|O2S2}!t1/~!t1E20O1S30!u:+31!t-$}O5g00_cS32!~F1Q!~A/6!#Dt$!s$,!#5#CUQ1kfS!#5#5S!#5#BW!#5#D!u]$SQ2Q!u9$!}}0TQ!}C8TQ!|o&k!s<2l!s<$m!s<2!{N8TQ!{/&u!s<2!x|%x!s<2!x-%!w`0TQ!w<,Q!w73T!w7B!sk'U!uX9U!uX8U!uX8U!uX:U!uX8U!uX8U!uX8U!uX?U!uX>!ygDYQ1kfW!yg6W!ygC[!ygJW!vw9X!vw8X!vw8X!vw:X!vw8X!vw8X!vw8X!vw?X!vw@!si'Y!u?8Y!u?8Y!u?:Y!u?8Y!u?8Y!u?8Y!u??Y!u?<!y6D]Q1kf[!y66[!y6C_!y6J[!v^8\!v^8\!v^:\!v^8\!v^8\!v^8\!v^?\!v^>!sg']!u#8]!u#:]!u#8]!u#8]!u#8]!u#?]!u#:!x]DaQ1kf_!x]6_!x]Cc!x]J_!vF8`!vF:`!vF8`!vF8`!vF8`!vF?`!vF<!se'a!tg:a!tg8a!tg8a!tg8a!tg?a!tg8!x,DeQ1kfc!x,6c!x,Cg!x,Jc!v-:d!v-8d!v-8d!v-8d!v-?d!v-:!sc'e!tM8e!tM8e!tM8e!tM?e!tM6!wSDiQ1kfg!wS6g!wSCk!wSJg!ul8h!ul8h!ul8h!ul?h!ul8!sa'i!t58i!t58i!t5?i!t54!vyDmQ1kfk!vy6k!vyCo!vyJk!uT8l!uT8l!uT?l!uT6!s_'m!su8m!su?m!su2!vIDqQ1kfo!vI6o!vICs!vIJo!u<8p!u<?p!u<4!s]'q!s]?q!s]0!uqDuQ1kfs!uq6s!uqCw!uqJs!t|?t!t|2!uY'u!#PW-2`!#PE$3!sm$!#QM18O1S34O2S35!#QM,36!w-/u!#RX8!#zJ'O2S37!t'%p!#XS;2hO1S3!t=$9!#Tp,3:O2S3;!t=?2o!t3'<Q2Z!uh%!tmCzO1S3=O1S3>O1S3?O2S3@!tq'3FB!sR%:O1S3AO2S3B!sw<2z!tJ%C!#:1$mc!tI?!t<%D!sX%EQ2ZQ35O5!sS4!tB%FQ2Z!s^$[O1S3GO5O!#A{LyQ1kfw!z66w!z6C{!z6JwQ!yG%!xy1xQ!xX%!wx1xQ!wa:xQ!w<%!v~1xQ!vl9xQ!vR4xQ!vE%!v=3!sY'y!t^8y!t^;y!t^8y!t^:y!t^5y!t^6!wsD}Q1kf{!ws6{!wsBp+01@!wvJ{!v$8|!v$;|!v$8|!v$:|!v$5|!v$8!sW'}!tF;}!tF8}!tF:}!tF5}!tF4!wFCp+01BQ1k!vl$!wL5!s=,!wOAD!wOI!su%!ut9p+01A!uw7!s?&!uz7!sA&!u}2!s<&!v$4!s[-B!t7;B!t7=B!t78B!t72!w7GF!w7&D!w79D!w7FH!w7MD!ub;E!ub=E!ub8E!ub4!sY-F!st=F!st8F!st0!vVGJ!vV&H!vV9H!vVFL!vVMH!uG=I!uG8I!uG2!sW-J!sW8J!sW-!uvGN!uv&L!uv9L!uvFP!uvML!u&8M!u&-p,3HLbg00a2!#|w$1!#|p,!tV&!$B7'1SO2S3HQ1F!#ms+b4O2S3IQ!$Ai%3J!sY/g00c<S3Kp,1pO1O2!s`%Q!s7'!t4&2S3L!sf&!#wW$dIS3MQ1FQ3IQ!sc13L!tT%!sP+cS3Np,!t_+Q3?O2Q34!$/V$!sA1!#C=21Q!#tJ$S3O!#Cp+Q1W!sbA1Q!sU1N!#w&$3PO3!sZ'!uU23!#95&O2S3Q!y;GS!y;&Q!y;9Q!y;FU!y;D3JQ3Qp,3Hsa!so$!$IC%elS3R!#CM-SQ1GO3S3T!xD&!$,-%!v1,3D!#Fj&UO2!s`$O2S3VQ1F!sm%!sW12aO1S3WO1S3X!v1%Y!tg$,3Hcfg00fL!zF%3mem!x@%!vl0!sq%2L!$Ig%!t`%!s<%!y8$!t9&^O2S3ZO2S3[!x;/!$%&&CQ2J!t1%!s:/!z2+2M!sr,!z-+!sD&L!sD0!z]-!xR,\!xRGY!xR&W!xR9W!xRF!#mUD3[Q3\p,3HRFg00gf!tU&!x14!x7&W!#L#-]O2S3^Q3]O3g00hh!w3&3GQ!$Hw&O2S3_!~G$!$I0&25O2S3`O2g00jF!s;&!~k&NQ2dO1g00k\S3a!sh,b!s|$!s7&!ta$sO1S3c!uA$+01I!$9p2p+01^!$9s,!vl$!$'r&m5S3d!sU4_!sU-O6!vf'!vc$_Q26!t~$nDS3ep+01Z!$;u$!x1Ea!x1&_!x19_!x1F!#fqD!uD6a!uD2C!uG0bQ1{O2Q3eQ2OQ3;g00oHS3fQ1W!x#-O2O1S3g!$>U%!sd1eQ15Q2|!$K=$3hO2Q!sO?1NQ1r!$LY&3i!tH+!#T4%!#7<%f!y:,!$&;+3!|E'Q3:O2!#TM+O1S3j!t@A|!t@+k!t@%1WO1S3l!s\8~!sI$g00oe!#8P0!s%GQ!{z,!s$9S3m!s,%n!tK721!tn%3fQ2OQ!$RA/!uu$!v,&3A!wZ'o!uo@2yO1S3p!ur&q!t&&;O1S3r!s_@30O1S3s!s_&t!wm&tO1S3u!t@A^O1S3v!s_&w!s_$!#83$1!wiAgO1S3x!s^&y!wl&!z?'1S3z!tEA!se${!se&|!ym'!#?[$10CS3}!#3I+~O1S40!svAAO1S4!yK&42!u='MC!u=B3=O1S4!$TQ%44!tV/!#6=0!$ED&2i!y5245O2S46O1S47!y88!s{&3:O1S48O3!vp<1Q20O1!{`'49!u;&!~e$1!#?M-!s$3!sx0cQ26!s`%+01^!#5BJe!#5B%c!#5B8c!#5BE!#p-A!s>%f0!t{0d!#4{%!#4/5eQ!#4J;eQ!#47$j!sA8kO2Q!#306e!#30%!}~6e!}~&o!sw8!}=$r!sA8!|w$u!sA8!|YBeQ!|C%z!sA8|O2Q!{X7eQ!{BCeQ!{+$!zJ7e!zJ%!zB4eQ!z&P!s{1f!wm=f!wm=f!wm=f!wm=f!wm=f!wm=f!wm=f!wmDf!wm=f!wm=f!wmDf!wm=f!wm:f!wmM!s^0g!~o/b!~oKi!~o&g!~o9g!~oFk!~oVh!ye=i!ye=i!ye=i!ye=i!ye=i!ye=i!ye=i!yeDi!ye=i!ye=i!yeDi!ye=i!ye:i!yeO!sy1j!wP=j!wP=j!wP=j!wP=j!wP=j!wP=j!wPDj!wP=j!wP=j!wPDj!wP=j!wP:j!wPK!s\0k!~5/f!~5Km!~5&k!~59k!~5Fo!~5Vl!yH=m!yH=m!yH=m!yH=m!yH=m!yH=m!yHDm!yH=m!yH=m!yHDm!yH=m!yH:m!yHM!sw1n!w3=n!w3=n!w3=n!w3=n!w3=n!w3Dn!w3=n!w3=n!w3Dn!w3=n!w3:n!w3I!sZ0o!}S/j!}SJ21!}S&o!}S9o!}SE23!}SU20!y'<21!y'<21!y'<21!y'<21!y'<21!y'C21!y'<21!y'<21!y'C21!y'<21!y'921!y'K!su12!vn=2!vn=2!vn=2!vn=2!vnD2!vn=2!vn=2!vnD2!vn=2!vn:2!vnG!sX03!|q/n!|qK5!|q%23!|q8!s=&!|qA7!|qV4!xf=5!xf=5!xf=5!xf=5!xfD5!xf=5!xf=5!xfD5!xf=5!xf:5!xfI!ss16!vQ=6!vQ=6!vQ=6!vQD6!vQ=6!vQ=6!vQD6!vQ=6!vQ:6!vQE!sV07!|7-22!|7K9!|7&7!|797!|7F;!|7V8!xI=9!xI=9!xI=9!xID9!xI=9!xI=9!xID9!xI=9!xI:9!xIG!sq1:!v4=:!v4=:!v4D:!v4=:!v4=:!v4D:!v4=:!v4::!v4C!sT0;!{U/6!{UK=!{U&;!{U9;!{UF?!{UV<!x+==!x+==!x+D=!x+==!x+==!x+D=!x+==!x+:=!x+E!so1>!uo=>!uoD>!uo=>!uo=>!uoD>!uo=>!uo:>!uoA!sR0?!zs/:!zsKA!zs&?!zs9?!zsFC!zsV@!wg=A!wgDA!wg=A!wg=A!wgDA!wg=A!wg:A!wgC!sm1B!uRDB!uR=B!uR=B!uRDB!uR=B!uR:B!uR?!sP0C!z9/>!z9KE!z9&C!z99C!z9FG!z9VD!wJDE!wJ=E!wJ=E!wJDE!wJ=E!wJ:E!wJA!sk1F!u-=F!u-=F!u-DF!u-=F!u-:F!u-=!sN0G!yP/B!yPKI!yP&G!yP9G!yPFK!yPVH!v~=I!v~=I!v~DI!v~=I!v~:I!v~?!si1J!ti=J!tiDJ!ti=J!ti:J!ti;!sL0K!xg/F!xgKM!xg&K!xg9K!xgFO!xgVL!va=M!vaDM!va=M!va:M!va=!sg1N!tLDN!tL=N!tL:N!tL9!sJ0O!x,/J!x,KQ!x,&O!x,9O!x,FS!x,VP!vDDQ!vD=Q!vD:Q!vD;!se1R!t$=R!t$:R!t$7!sH0S!wD/N!wDKU!wD&S!wD9S!wDFW!wDVT!ux=U!ux:U!ux9!sc1V!sc:V!sc5!sF0W!v[/R!v[K!$Gr%2!$Gr82!$GrE2[!v[VX!u[:Y!u[BZ!u[/UO1O3g011US4:g0126S4;g013>S4<Q1c!sw$g014DS4=!tx$g015HQ1BQ1yQ1B!$:$$yQ1BQ3~!s9'2sa!s:&!$?X+!s5%G!sI+MC!s:2!s/027Q1B!xJ$!s$2S4>g015eS4?O3S4@g016lS4Ap!%Sj&!v8$!%Sm&!%Sc%O6g018:S4BO4S4CO3S4Dg019>Q29g01:Fg01;8S4EQ!%MF9!s%^ZO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4!t7$[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4ag01<@S4bQ1GO1O4S4cQ1yQ!x_$=HS4dQ4EQ!sV%eQ2bQ2Z!s7$!sq$fO4S4g!sU%Q4dQ4eQ2PQ2Zg01>PS4hQ4fQ4bQ2\O1O2S4iO4S4jQ27Q4;O1O3S4kO3S4lg01?XS4!$Sb%4O2Q!$Zo$1G!s4%!s1&R!sF+O!%bH/Q4m!yu%3A!sS'!#Hy$2S4n!sc'!sA+Q3S!se21ji236__sat9pB2123i247!s6$10!s7$4S4og01@IS4pp-0Q1BQ27g01@eS4qO1g01AQS4rQ!s3&B1S4sQ1Bf!ul$tg01BOS4u!z|$g01BmS4vg01CQS4w!s;'D<S4xg01D[S4yQ4yg01E;S4zg01E[S4{Q!sQ&Q4xQ!sG$Q!sB$F?S4|!sB;cS4}Q1Bg01GNS4~!}F$GO2g01H1S50g01HXS51!|m$3O2S52O4g01I;S53O7g01I[S54!t+7f3O6S55O7S56g01J?S57Q4y!u@$Ja!sX7Q!tu9Q!tp$Q52g01KES58Q!tv%1GO2S59O4Q53O7O6O8g01Kl!si,zO2S5:g01LNf0f2g01M@S5;Q1wg01MZS5<O2S5=Q1S!s9%N:f0f2O2Q5<O3dg01Nf!t6%f1O3O4S5>i254__ff!x`$5i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__p!s4%9!y:&1!$WD%f0O!%uG$5?!t^$Bf1Q1GO3g01OE!zI/pB1128!s+$9f0Q3`!#6&'fpO3i2:7__arith!tQ$:i2;;liafast_de!tu%;g01Ob!t5%g01P;S5@Q4CQ4aO2Q!s1&!~I&2O3O1eQ!#7y+!sC$cO4eQ4:!~0$DQ4gQ4kg01Q?S5A!sN+!%I1'!s&$+021g01RIS5B!#8L'B!tQ%p,1Sf0O3i2<1z!v;$<Q4oQ4p!|R%!|@$Q!|H&Q4tQ!|4&!yDCQ58Q52!y4&Q5:Q5>!w}%!wq%!wh%!w`%!tY+f0f0O3!w%%f0p,1SO1!vf%!vW%!#3g&!$R\%fQ34g01Rg!#7U$5CO2O2S5D!|N$SGS5E!sT$5D!uFIv!uF9{!|:V9Q50!ut,S5F!sV@g01SjS5G!vW&!|m&!$hF3!%+P-O1S5HO2O3Q50g01TMS5IQ1B!sb'WO2S5JQ10!%`z$3S5K!tZ+LO7S5MQ!~l&!uV;!u%B!~m%U0S5NQ!tH%5JQ1<O3S5O!~p'7O8!xfFCQ1!$m1%f0Q5HO2!$e]$5PO2S5Q!}W&!~b$2S5RQ1If1!%t1%!}G/!yD%fyO2S5S!yI/O3O6O8Q1aQ4rQ1@O1S5TQ5T!#EP&?Q5TO1S5Ug01UWS5V!|O&Z!$\~%5@Q!#Av$\Q4@Q!#@>1Y!#@>3Q4BO4S5WQ4eO2S5XQ2bO2O1Q2ZO4g01VWS5YQ5Tf0O2S5Z!#Cg%Bg01W9S5[f0O1Q5@Q5WQ4f!~Z$2i2=2bs!vM$=O2!~h4g!~h1!#=O'Q!~h/!%[\%Q2]p+025Q!~a$Q2]!},+Q2]!}-%!~Zj!{/12\O2O3S5\!~p$\!~pQ!y,%2\O2S5]Q5]!~|BQ2]Q5DO2Q5E!s1%!~X_!|3E!~cG!ug+!sSA\Q5NQ!|JR!|,-Q2Of1!vF&^O2Q1IQ5^!|66Q!|+;!{|/5UQ!{o5XQ2P!{2+Q!z{,Q!zv1i!zv%!zp<jO4eg01X6S5_!zu%O2O6O6O6g01XWS5`!sU/!#F5%cQ4l!#>A$aeQ5ag01Y^!s?$!t&'ZQ5WO3!sU'j!s/'!#Fv'c!#FP+O3O3S5bf0O4Q!t;+ZQ5WQ5bO4S5ceQ5cg01ZlS5d!#N?/]Q3yO2S5e!#ae7]Q3qO2S5fQ3rO3S5g!sG524O2S5hQ48O3S5i!sh6wO2S5j!#W}$!#i?$S5k!sN6tO2S5lQ3uO3S5m!sG54!t8$nQ47O3S5o!sh6|O2S5pQ40O3S5q!sh62O2S5r!#YX-S5sQ4pO2S5!tM$uO2S5vO2S5!u+$xO2S5yO2fDQ5dQ5gQ5yfP!s1$iQ5xf4!s1$kQ5wfH!s1$mQ5vfL!s1$oQ5uf8!s1$qQ5tf@!s1$sQ4pf<Q1jO4!s$1!t{,5eQ3e!#7J+]!#7J5Z!#7J:zQ4aO2!#\$05f!sv&5zQ!#M1'3:O1S5{O2S5|!sW4h!sW,5{!sD4j!su-e!sD4l!sD-b!$jt$5}!sL4n!ta645O1O2S5~!sT4p!sT-EQ4^O1S60!sL4r!sL0!#RP$4`O1S61O1S62O1S63!s\&4pO2!s$1S64eQ6!}}$[GQ5z!wA%1yg01\OS65!#:p$\oS66O2S67g01^7S68Q1BQ66Q3xQ4aO4Q1yQ67Q!s=,pQ5|!s=523Q5{!sT6vQ4e!s=6sQ5}!s=543Q5~!sT6{Q60!sT61Q63O4Q27Q67!#Ws4S69O3S6:eQ6:Q5dQ1CQ3HQ1Ip!%Hs9!s%p3!&Fl5!s$OS6;O1S6<O2S6=!#_g%!#99&3~O2S6>Q1IQ3~Q!sJ%?O2S6@!sM&4n!u]$2sa!sD&AO2S6B!sk0!$}|,6CQ1I!$}|,|O2S6DO2S6E!sY1GO2S6F!sS$G!$p,5!&#J$!u8,!sU$HO2S6I!sn/!#4V$2S6J!tt%MCQ!sQ%KO2S6L!sQ&!t6+!t]%MO2S6N!sB31RO2S6OO2S6P!sB4!tn$6;!tZ%QO2S6!sT$S!#5r$6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2Q5dQ3HQ6=!#@&$!#WS'!#K_i5FQ55O7!#@I'5F!#?1B!#Ro$S6[!#Rr,Hf1O2Q5R!#RS4S6\f0Q!%4R+!#I%+6]p,1Sf|O3!#Bt/!u\y5Q5L!u\-!#QCCN!#Ed%!zw%^!#L|&6_!v<I!v9+f1Q5PO2!#KN$6<!#B<0!#Um+H!v%7O4Q5dQ6@Q6Z!s/$>Q6?!v=+!t0'BQ1yQ4qg01^WS6`g01_CS6a!#6S$_lS6b!vg$!y}$cQ!s?$Q!s:&RQ2S!}0%d!s9'SO2S6eO3O3g01`US6fO2!wL'O3S6gQ!#^R+aAS6hQ1BQ!#^X$2O2S6if!s@$_S6j!v|$O4S6k!zX^!#]A84O6S6l!x=/!#T:l!#ST21Q!&'{'1S6mO2Q50Q!#_H%!&[`%2S6n!#Km'!u$95O6S6o!z?L!#J%$!#M-&6nO3S6p!#Ib&8!zACi2>4__x!#G{$>!zO%i2?4__p!s:%?!yV1!}v$!#tg&FQ6mf2O2f!#e}+2Of2f3O2S6q!#e>0!{+->!{2%!s+$?f!&M?$!%A|$!%%x%Q3fQ3PQ!&aa-!w+$mO1S6r!tK+!%-1%!sN-!s<$!s4&Q1tO2S6s!sd$6]!t'+!|L%p,3HttO6!#3U7!ui1!|D&Q6`!{y1UO2!s7'!|;&g01b=!s-&fQ1BQ3PO2Q6dO3Q!|7%O3Q!|41!#4\'!|+%6if!s1+!{{%f3!|A&3O2O4O4!|-Z6o!#5&1!|lQ!zg96O6S6t!#QwX!zn$6ng01cOQ!|Y+!vN$!|?&[O2S6u!vR$50!#6`&rO!#a,'!}ga!}B&vQ50Q6u!}HB7O6O7O7!}IK6pQ5NQ!#8W'!};E!}3%i2@4__x!#Xz$@!#8j%!}9$i2A4__p!s@%A!z_7Cf3!#92%Cf5!|_+f2!|X%!yS$2Q!|I5f3O2f!%q{'IQ6q!#9n0!}n7@!}t/!s+$Af0Q6s!~m%!|u+!#q}%!}C'!}488!#:`5BQ6YQ5dQ4nQ6A!}H9!#9P+!|:'!|K'2Q!#9B,wf1!s5/x!#edv!zu&]O2S6y!#8<,7O2S6z!ym'6lO7S6{!}4Z6o!tiWg01d2S6|!v8$z!tw'UO2S6}!|a%!#j`+6tO7O7S6~!#C`/!ztI!zf/!z^:!#on$]f1O2f2O2S70Q1Cf4!ze'Kf2!tg$!sF$5O!sH$1Q1U!#94F!z>+3YQ3TQ3Zp!%LP$2safvfzO7!#8-D!yd/!y:[6l!~pBz!w7$!#jG&O7S72!x|t6t!#F%D0Q!y$3XO2S73O3!#aT+7S74!tk+6_!xwof2Q1Ff1!%YQ&75!xw'f5!s?%!x{%X!#Ue'76Q1If2!#4DD!x~4VQ3T!z6%!y%$O2S77!y3?!#4,%EQ6X!s/$CQ6D!#J~a56!#M@S!t:&5?!#M67!#xc1s!#L|~!#L|,!ylF!#kU%5!#=5'!#MVV2|!se,!#MPS1Ff0!tO%!#MW%2|!#MW:_!va<!xs&IQ6W!s/$FQ6Hg01dU!t5$Fg01eC!s1+f8O3Q1GO4S78Q5;g01f]g01gCO2S79!sq&LQ6V!s/$JQ6K!#mH%6[Q!#RG$!#VI%!%V:+!s6$p,3Hmc!xJ:!#;LD!#Df%2Q6wO4!#;I-!#52y!#;8%zO2S7:!xz,3c!xz8!#5BS!ySE7:!z2^6G!z2-!#5?U!#568!%[2$!#53%If1f!#B@&f2!t@$!#M/I6JQ3b!y5+!y3$fr!y5&6!zv6NQ6U!zv'MQ78Q!zE+PQ6T!s@'O!s@0SQ4p!s@'R!s@+!#j84!#j:%!#^O%g01giS7;!#j<%^!#j<5[!#j<97<Q4]O2S7!&{B%7=Q6<!vM&!t-+Q7;Q7<Q4^O2S7!&zL%7>!sO>_O2S7!&w5%7?!sO>`O2S7@!sO&@!#3z$!sO761O2S7A!sO&A!y?%!sO82O2S7B!sO&B!sO=2RQ62O1S7CO2S7D!sW&D!tQ=2RQ7CO1S7EO2S7F!sW&F!&yb%!sW:EO1S7GO2S7H!sW&HQ6Q!sW$!#k54O2S7IeQ7Ieg01hmQ7<Q1yQ65g01j6S7JQ1BO2S7KQ68Q!s4$Q4]Q6<O4S7LQ1yQ!s@0^!s@&M!s@4_!s@&N!s@4`Q2|O4S7O!s@361Q6GO4S7P!s@42!s@&Q!s@37C!st&R!s@4EQ1RO4S7S!s@4GQ6QO4S7TQ27Q7KO1S7UO!$DR47VO2S7WeQ7WQ5dQ!#FU'1G!{^3]!{^2Q2Sf0O8S7X!wV&X!x/&S7Yi2B1x!~M$!sv%!s|O!#_x$!t%%Z!t%&Z!t%+[!s|%S7\!t#TT!sz%]!sz&]Q1t!sz%^!sz'_!szTU!sz%`!sz&`Q1NQ1PO1S7a!t&%b!t&'c!t&TV!t&%d!t&&d!uz+e!sz'f!szTW!sz%g!sz&gQ1NQ3mO1S7h!t&%i!t&'j!t&TX!t&%k!t&&k!t~+l!sz'm!#l^$7nO2S7oO2S7!s5$qO2S7rO2!#OD$jUS7s!t5$f0O2Q7YepB012BQ5dQ7\Q7r!{E$s!tR$!sH%[!sH/_Q7q!so%km!tq$!sJ%^!sJ/cQ7p!sJ%m4!u8$!sJ%b!sJ/fQ7o!t8&,2B!tZ&e!sH/jQ7n!sl%nL!'/e$g01o3!#B`%0O3Q7hQ1jQ4p!#F43!#@J%!$2:I9!#=m+!wm$!#Zs&!#=i8Q!#q&$7hO2f!$Hv$:i2C7!$AH%!s7$CO3Q7i!uB/m!$1h%7sg020Q!u:+2Q7l!sN'!#<&2!y72g021dS7t!#<%%`!#<%5]!#<%:u!#3S$3S7v!yT&v!'3@+!#3K57tQ7u!#31,3S7w!s_&w!s_GT!sZ%x!sZ&x!~i&!sZ@U!sZ%y!sZ&yQ!~A%!sZ@V!sZ%z!sZ&z!tjGW!sZ%{!sZ&{!xb%!sZAX!sZ%|!sZ&|!t61!#;f2S7}eQ7}eg022i!wu&_!wu6\!wu9!#9a22SQ1R!s=6!wd%!sB9TQ1t!s=6UQ7a!s=6V!sk9WQ7h!s=6X!sT%!#;532S7~eQ7~Q5dg0242!$46%^Q7uQ68g025:S80Q1wg026@!$Td&eO3S81Q29O4S82O4S83!#E0%!wH%2QO!&/S$fQ1YO2!#Z&e!#_7D!#]g,!#pRN!#QD%PO2S84!#Xh+!#XVk70Q71!v5'Of2!t9&5!#X1R!#^14xf|!#^1s!#]@D!#[u,!#lcE!w#,e!$JC%!$?B,!w&m5Q76Q!#i|&2eO2!z5$!#\2U!#[}/!w#4!#8,%!x:&Q5@Q7u!$H0$86!$?|$!&81&86!tU,O2eg027FS87Q7uQ81O2eQ1wp-0g028KQ!|m$Q82O3g028h!}8-g029l!sF-S88O4Q!sm&8O2n010!s#$20101eQ83eQ1jO4g02:I!~$/1yQ65!so%O2S89Q82Q27Q89O1O3S8:O4S8;eQ8;Q4:Q65!s%$6!#J-$8<Q7JO2S8=Q8=!sl$<Q7Jp-0f0!sM+p-0f1g02;RS8>!$iV%68Q1=Q7J!$L-2f!#6R5c!#6R8f1O2f0O2O1f2O4O2i2D1yi2E1si2F1kn200112D00012112E12Fi2G1ai2H1n!sD&G!sD'D12H!yT$GS8?Q68!u>%Q68!u9%Q4eQ2bO4Q2ZO4S8@Q1y!uf$!sN8P!sN+A!ve$=O1S8BO3S8Cg02<WS8D!u|&3^Q3]!$XR$Q5CfuQ5;!{}$CO2S8E!#A?f!#u+$!#Y}%4O2S8F!#ABC!#|<+34!#AG+!#A<$S8G!#b:/!#b=5!$'?[6l!#q-W!#i<$52Q!#o3&!$&4+!s^An!#iz+52Q!#io28H!#4x+!td`yO3S8I!#9L+6n!#5K&bO!}l$J!t}H!sc%8JQ8F!#6$%!s7%I!t0&!#mg+!#66O!#]H1CQ!#q=$0!#q='!#kS'0!#kS-8L!sR,1!#uK$8M!#6_%bO2S8N!#5C+N!$kB$2OQ8M!sQ&OO2!#eh5!#6y%f0Q3Tp,2sa!#6l%3HsaO4S8P!#6l/:Q!#3TCa!#3T5^!#Gw98Q!#7R%R!$X\-O2S8SeQ!s&'4:Q8=Q8?Q8AQ8BQ!~#3Q!~#+8EQ!|8g!zCb!z5284O3S8T!z,OT!z,+!ywd!yI+8MQ85!y5,5!y5%!y&AQ!xkL8R!$UX-O2S8UeQ!s&'5_!x-%!$T{$g02=bS8V!so&8Q!#7}%8@Q8CO3S8WO3S8XeQ8XQ5;Q4r!#7r%YQ8WO2Q1SQ8Yg02>hQ1cg02?oS8ZQ4QQ5<Q1yQ1wQ29Q27Q1w!#<6$[!s<$?Q66O1Q5YQ66Q4fO2!s<6i!$26$!s<&!$IR$S8\g02ALQ1iQ69Q7Vg02BXQ1BQ4>O2Q8:O5S8]O7S8^Q!u/%_dQ8_g02C8p,2fxQ1cQ!tn%8[Q8\!sk%Q8:p+02cQ4>Q4?!|:3`!|:7Q!&%T&2aQ1lg02D!$lw$nO1S8`Q1y!u9$E!#L8%!s4+!$>4%!s9/T!s40U!s40V!s40W!s40X!s40Y!s40Z!s4,e!s/'i!sF,4H!sF,!$Q]&!$<c-!s%%38!$IA/8aO1O2S8b!s`'bQ!$8d$!s4$!s=,hg02ELQ5~Q2rO2Q5}!xK%!tH&M!tv/4N!s40O!s40P!s4+5~!s=-R!sK,a!s/&60!sO'|!s8'3!s8'}!sa-!vP04!vP04Z!s40[!s40\O1Q27!zD%3!s$aS8cQ27g02FTS8dO1Q2RQ7G!t<%7KQ!#gk'!#gZ'!#gI'!#g8'!#g#'!#fn'!#f]'!#fL'7TQ!#Sr46Q!#Sr<!sB8T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=84F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9!xm94!xQ94!xQ94!xQ94!xQ94!xQ94!xQ94!xQ:[!s=9\!s=%!#nX6!s$cQ1yQ80Q8!~R$80O1O3!~\$5!s<$0!#<C$!s@%Q1!#PB$=Q66O2S8eQ68!s4%Q8AQ4i!u/%!s=0@Q4f!$]E$8e!#3U%9S8fQ5b!#<n%5;Q65g02GZS8!#W<$;!#6v$h!sl$!s9+Q!s[$O4S8i!#<t%hg02Hc!#;#+5<!#;&%8]Q!$jp&8Q8iO3dQ5=g02IdS8jQ16f!uA$6f1O!&Z$$SQ16f2O1f!#h[$1!$uM$2JBS8kf3f2O2Q!s/$1!#I0$l!#@=$!sN%Q8k!'yD$!s/%0O2!sh&6f3O1!sA$!%<0%S8mQ8l!sB&4O1!t$$!sB&g02Jlf2!tO%f0n20!#Tt&12!s-%0i2I2b!$Mh$Ii2J2b!%+Z$J!s+$HS8nQ!uR48mpB112I!s+$J!s+$HS8of0Q1<Q1kQ3eQ1iO1S8p!#Q9%1!vy&!uM$!sK%!uO$Q1<Q8pO2O3dO4i2K1HpB212Kf6f5!+2Z$Q5BQ8YQ8W!s+$!#B:&!#H^$d!#H^5a!#H^:q!%'t$L1l!uO$Lf1Q8^f0O6ON!%A,-g02KPS8rQ8qg02LUQ8fO1S8sf!%La&v!u>$wQ!+$x$2MYg02NaQ69g02OiO2Q8!$O>$29O3S8t!$hK%!%A2'f!%A24!tD%PlS8u!#Y=%bQ8qQ8fO4!%Bc:d!#Ai%b!%Bc2!$iX$!u2$R0!u2&vO2O1g02S2S8wQ8q!s_$g02T9!sG&xO!%}A&!#NM$!v?$2O!&sj08r!w<&e!w<6b!w<;yQ!vY0!v-5g!v-8Q!v%+cQ8y!v%@!&S3%2c!v%:yQ!uw%Q8wQ8y!sy&!uh9!%F}Ff!t=&d!%F}8d!%F}Eh!%F}@f0!w83g!w86d!w8;z!w8Ci!w8BeQ8z!w8@g!uy&e!w8:z!w8/z!sy&!w83!uW0h!uW6e!uW;{Q8sf1!uW6;!#6H$!u]&j!u]BfQ8{!u]@h!u]&f!u]11!u]'{!u]/{!sy&!u]1!ygGj!t5&h!yg9h!ygFl!ygD!w0+j!w06g!#sk98sf3!w,86!w,-m!w,B!#u4&k!tG6h!xQ;|!w_@k!vP&i!vP14!w_'|!w_/|!sP%!w_4!uK47!uK-n!uKBj!uK&l!uK6i!uK;}!uK@l!uK&j!uK15!uK'}!uK/}!sP%!uK0!z&Gn!t3&l!z&9l!z&E30f1O2S8~!#4n@!vy19!#@U$~!vp>m!vp&o!vp6l!vp:90!vp@o!uc&m!uc18!vp&90!vp-90!sP%!vp2!to-n!to%30!to6m!to;1!to?30!to&n!to19!to'1!to/1!sP%!to-!x_F32!t1%30!x_8!s=&!x_A4!#3cD!vB&30!vB&2!vB6o!#3k:!v?>3!u4&1!u41<Q!%-},33!t;530!wW;2!vq/2!t&%!vq0!tW94!tW&2!sN$S93!tZ+=Q3e!#]B$94!sH,O4S95f0!vB$B!s{0!sa3!u=+4!u=61!u=;6Q8`!u=+6!tF%27Q8d!%-p$!uB@!&BS%3!&BS1>Q!u7%!se'!x^%ef0O1Q95Q8nQ!#IV'oQ94!#IN&n!#IN2o!#IN'94!#IN%!#II$!yn&1!+Kw$nQ1jg02U<!s4%O2dO3Q94O3Q5BQ1=Q94!sS$!u997!u9&5!wU&7!u<+@f0!s?,O4i2M1b!wL$Mf1Q1of0O6!s{;6!s{&4!v61?!|9&!s=%O4g02U_!}-D8!ss&6!}-96!}-F:!}-?!%8;$!yo0!u{-!t4&5!t4/pf@!%bf%!%c''tO4S98!tL1;fB!#;N+39!tR5S99!~S$5dQ98Q99!tV$!%;M+f@!%=g$9:!%=g$9;!sD3|O2S9<!%<1$9=!sD242O2S9>!%<-/9?!sK34O2S9@!%==$9A!t/3tO2S9B!%=|$9C!sD3wO2S9D!%>j/9E!sK22!t/$FQ!&yt+8aO2O1S9GO3S9H!sU21~O2S9IQ!sD%J!sp06O2S9KQ!'','46!'&Y/9LO3S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9T!#@B%!u@-yO2S9UQ3zO3S9V!tD01O2S9WQ3eQ1tO1S9XO3S9Y!%0S$9;Q9T!|t&!xT%7!&;>$1!%\B$=f0!x%$!|E&jQ9:f8Q3q!~P$wQ1xQ3qQ28!#I<$O6!sy$=Q9S!sy3|!sy14!%MA&MfZQ9<f8Q3|!sy-|!sy3?Q9R!sy242!tt2!y;,!t$&VQ9>f8Q42!t$,42!t$3AQ9Q!t$34!t{27!sy+RQ9@f8Q44!sy-4!sy3CQ9P!uv3t!t{2u!sy+fQ9Bf8Q3t!uv-t!sy3EQ9O!sy3w!uv6!{&%!t$&bQ9Df8Q3w!t$-w!t$3HQ9Ng02V9S9ZQ1=Q!{O%!#:#'7!#:#54!#:#:[g02VWS9\Q8c!|E$O2O1Q9Gf<Q24O1!tU$=Q9GO2S9]O6Q9H!#8-&G!u@/9G!u9'S9^Q9]!{3&9G!s@$eS9_Q2;f!&91$f0O6i2N1ApB212N!uI$JQ9MQ!uD&I!#Au&[Q!te%1~!te/1~O1Q!tZ%J!tZ,9^Q!t2'1~!t2%!t,&!s|&K!s|326!s|'Lf<Q26!uc,LO2S9`O6Q9M!t/'L!uc0L!uc'Q9`!u`'L!s=$e!u]&6!tQ/!$^'35dQ9VQ9Y!y53y!y52z!y-+^Q9Uf8Q3y!y--y!y-/!u\&W!u\41!u\'Xf<Q21!u\,XO2S9aO6!tV,9X!u\0X!u\,a!u\'X!s=$!u\'1!u\3Q98e!#:,$f:f1g02W[f1Q28Q28Q5=f0O5O2i2O2Hr!t$$O!s+$1!v4%i2P3Hms!ss$!#}r$Ki2Q4__rc!s4$Q!sS$Pi2R4Hinv!s4$Rf1f0O2n211100001012!#dL%!sF$Ki2S3Hf!t<%S!sSET2H!+_z$T!sRC!s+$2!sL'0!sL-12B000i2U1e!u-$Ui2V5Hacc!uQ%Vi2W4Hac!uK%Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!sk%[i2\4Hsc!$6I$\i2]3Hs!sx%]i2^3P15!to$^i2_3P!$&e%_i2`3P14!s3$`!uW+0!v';a3P2!s3%a!vXEb3P2!tB%b!v37!sS1c3P2!yr%c!sSEd3P2!#Ak$d!sSEe2P!$CA$e!sREf3P26!s3$f!uVEg3P2!vX%g!sSEh3P1!uV%h!sSEi3P1!uV%i!sSEj2P!u%%j!uVEk3P1!xh%k!t#El3P1!t$%l!sSEm3P1!s3%m!sSC!tu+!y}6!~A%n2H!|7%ni2o3Hml!s3$oi2p4HRF!$2l$pi2q2_!$B/$qi2r4Hsp'!s4$r!t/Es4Hsa'!s4$s!sh't3HS!sg%t!vg?!sg%u3D3!wh%ui2v3D8!uR%v!tI?!vG%w3D4!$4l$w!wvEx3D4!s3%x!sSEy4D1!yM&y!sTEz4D13!xM%z!xME{3D7!t%%{!sSE|4C10!|$%|!v/E}3C9!tV%}!t%E~3C8!v\%~!sSD303C5!t$$30!sSE13C6!u&$31!v[D324C!$9z%32!sTE34C15!v\$33!tWE44C14!tX%4!t&E54C1!#79$35!t&?!zu$363_H1!sS$6i374HAG!sa%7!wmD383_H!sS%8!sSC!s+$q!t\+!}<;393HR!sy%9i3:4HFBa!s4$:i3;3HLG!s3$;i3<3ROL!s3$<i3=3LD!s3%=!u'E>3R!sS&>!t]?!sS%?2HC!sR$?!w=E@3ovf!sS$@i3A2!tm&Ai3B2!t?&Bi3C1m!s1$Ci3D2m!w>%Di3E4regs!s4$Eo").
Qed.

(* ---------------- the level's head, +0x1514: n = bl_count[bits]; to the walk when n <> 0 ---------------- *)
Definition QL : Z := (addr! (AddrA.f_build_tree + 0x150c)).
Definition QI : Z := (addr! (AddrA.f_build_tree + 0x1550)).
Definition btCq1 : cfg := CFG FB [] [EVar 1%nat] [QL; QI] [].

Lemma q2_outerA : forall regs m1 m DL OL bits h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  O3 regs MC bits h ->
  let n := arr_get BC bits in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1514)) : word) m s6a_rom)
            (mkst R (if n =? 0 then ((waddr! (AddrA.f_build_tree + 0x150c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x1550)) : word)) m s6a_rom)
    /\ (if n =? 0 then O3 R MC bits h else I3 R MC bits n h)
    /\ (forall r : reg, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL OL bits h (HC & RDL & LDL & ROL) HZ Hbits Hh HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P24 & P23 & P25 & P20 & P26 & P9 & P14 & P12 & P15) & P22 & P13).
  assert (Vb : pb BC bits = arr_get BC bits)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  cbv zeta. destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - run btCq1 VBq 20%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; sa; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    all: try vclose.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose.
  - run btCq1 VBq 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 4 (EVar 38))] O3P
        [S; T; sa; ML; h; MC; bits; 0; 0] FC DL HP DP BC.
    all: try vclose.
    bt_blk_nomem Hms ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
    all: try oclose. all: try (bt_nf; rewrite Vb; f_equal; lia).
Qed.

(* ---------------- the latch, +0x150c: bits--, the phase's end at bits = 0 ---------------- *)
Definition QX : Z := (addr! (AddrA.f_build_tree + 0x1624)).
Definition btCq2 : cfg := CFG FB [] [EVar 1%nat] [QO; QX] [].

Lemma q2_latchA : forall regs m bits h,
  1 <= bits <= ML -> 0 <= h <= 573 -> O3 regs MC bits h ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x150c)) : word) m s6a_rom)
            (mkst R (if bits - 1 =? 0 then ((waddr! (AddrA.f_build_tree + 0x1624)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x1514)) : word)) m s6a_rom)
    /\ O3 R MC (bits - 1) h
    /\ (forall r : reg, reg_in r [22]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BtA_17 ()) [] "#+$5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%5<S1@Q1@g0075S1Ag00:6S1Bg00>1S1C!t>$f1O2S1DQ1Bf1g00JWS1Ep,1tO1O2O2Q1AQ!sW$:RS1F!sR%G!sR$Q1CQ11!u+$1!s%-!tR&!u>%H!s,%IO2O2g00I@S1Jf5p,2MCf3f2O4p,3HLbg00a2p,1Fp,1Sp,1pp,3PBLO4!tL$AQ1BQ!sB%O2S1K!t^%ZJS1Lp,1Sg00b4O2S1Mg00@;S1N!th$!vk,O!tx'!s%/!sB&PO1S1Q!s2%RO!uT$SO2O2S1T!tJ/g00c<S1Up,1pO1O2!s<$LQ!s7'!t}&2S1VQ!sf%Q!w3$dIS1W!sR$MQ!sc2V!uE%!sP+cS1Xp,1FQ!uK%!u9'!s%%!yQ$YO1S1ZO1S1[!sl%C!w3$S1\O3!tw$!sf=!wi+!s2/!s{$]O1S1^O1S1_O1S1`!x#'a!x4+2Q1O!t/A1Q!sU1CQ!z~%bO3!sZ+!vG13O2!s$'S1cg00C7S1dQ1>!s%$Ag00CQS1eg00DYS1fp,3RNGg00EmS1gp,2fxf9g00FnS1hQ1<!uc7!|i5!ux+!s+%!up$i!zk,O1S1jO1S1k!s6,l!sC/mg00GQS1nO3S1of8g00GmS1pO5Q!tc'0g00L5S1q!}R$2XfS1rg00V7S1sf7Q!}#&O2S1tQ1FO2Q!u561!u811Q1j!ts/!t^,uQ!tY%v!sl:!u30w!sS&xn010!s#$20000f8Q1pO5!|w&Jf0!}Q$Q1tf6O4Q16Q15O1S1yg00>OS1zQ1qg00LUS1{!uc$M\S1|Q1y!tQ$5!tQ$iO1S1}!t=&~g00N<S20Q1yO1O3S21!~g$N\S22O3S23Q1z!#4w$O<S24f2f1O2S25Q24f;f1O2O3!#4|$i201rpB1120O2O2i211RpB0121O2f0Q1TQ1cp,3Hsa!uA$z!#5L$elS26p,2sa!tj$:O1S27O2S28Q1FO3S29!~A'sp,2sp!vc1[!v^+2:O2!sm$O2S2;Q1B!sz&!s\7!wG+7O1S2<O1S2=!so,>O1S2?!{`$2@O2O2p,3Hcfg00fL!#5X$3mem!|p%!|C0!t8$g00VTS2AO7!#4L+2A!sA$O2!te&pQ1SO2S2BO2S2C!}o/!t|&2AO2S2DQ2A!~6$g00U3!tE%Q!s<,Q!#4g'2D!t%,!#4c+!sD%V!sD0!#5:,!~=+2EQ!~8-Q1eQ!~-'!|D+?Q1of>Q!|X1Q!|S$Q1rQ1sf=!|I-2F!|I&vQ!{44>!{482Ff<O4Q1yQ!z,'Q!yw%A!yw/!yr,!ym-2CQ2Eg00hh!y>'CQ1PO1S2GQ!#;l+S2H!sB$!s7&!sK$QO1S2IO2S2J!{X$jF!sC'!sn+1Q2<O1O1g00k\S2K!su,L!xF$K!su-HO1S2MO2O2f=Q1JfC!#<2$Af@!ud$g02YCS2NfD!s>$!#=M%!ua%4fDQ1~!tS$nDS2OfBO1O3!sD0!}s+!#4''!#;e$2!ua$!uA$R!~0%2SO2Q2OfAO1O3O2!xJDFQ1ofE!xJ?D!xJ/T!xJ=E!xJ9TfC!xJ8H!xJENfF!vL7G!v--!~&$!u|%U!v0%V!u~&W!u~$!#<\:!vc%_O1S2XO1S2Y!#72,2ZO2O1S2[!|v&!tF7^O1S2\!t9&]!t9/g010CS2^!yC,!t4$`!ss>1Q!u3'a!sx&b!sx$!us%1!s`>ZO1S2c!s[&d!uh=!#<I'`O!#:C02eO2S2fO1S2g!t6>2Q!y{%hO1S2i!t>&j!t>&!vy5!s%A1!s%@R!tp1!s$IS2kO1S2l!u9=!#86$m!u1&n!v~'sa!v~@2Q1P!t-%o!s`&p!w':!u6'2X!tf1q!yb%r!th>UO1S2s!t-&tO2Q!sT%!sQ32I!sI&u!tQ'g00^;Q2fQ1NQ!#Gk+!~x&vO2O2Q2k!tN%w!#CY-O2!|`2HQ1~!#3=$F!#4%0HQ!#3V&E!#3VIJQ1ofI!#3V>H!#3V-x!#3V<I!#3V8xfG!#3V7L!#3V@!s>%f0!uR,IQ!#3&$!~E3JQ!~/%`!s>5!}M?JQ!}7%g!s>5!|7$l!s>5!zD?JQ!z%%r!s>5!y95JQ!y'%!xTAK!uO:K!uOAK!uO:K!uO:K!uOAK!uO:K!uO7K!uO9!s_0L!z{+J!z{1L!z{+I!z{JNQ1ofM!z{?L!z{/y!z{=M!z{9yfK!z{8P!z{SM!x::N!x:AN!x::N!x::N!x:AN!x::N!x:7N!x:FO!u5AO!u5:O!u5:O!u5AO!u5:O!u57O!u57!s]0P!zG+N!zG1P!zG+M!zGJRQ1ofQ!zG?P!zG/z!zG=Q!zG9zfO!zG8T!zGSQ!wxAR!wx:R!wx:R!wxAR!wx:R!wx7R!wxDS!tl:S!tl:S!tlAS!tl:S!tl7S!tl5!s[0T!yd+R!yd1T!yd+Q!ydJVQ1ofU!yd?T!yd/{!yd=U!yd9{fS!yd8X!ydSU!wW:V!wW:V!wWAV!wW:V!wW7V!wWBW!tR:W!tRAW!tR:W!tR7W!tR3!sY0X!y%+V!y%1X!y%+U!y%JZQ1ofY!y%?X!y%/|!y%=Y!y%9|fW!y%8\!y%SY!w=:Z!w=AZ!w=:Z!w=7Z!w=@[!t8A[!t8:[!t87[!t81!sW0\!xM+Z!xM1\!xM+Y!xMJ^Q1of]!xM?\!xM/}!xM=]!xM9}f[!xM8`!xMS]!v{A^!v{:^!v{7^!v{>_!so:_!so7_!so/!sU0`!wj+^!wj1`!wj+]!wjJbQ1ofa!wj?`!wj/~!wj=a!wj9~f_!wj8d!wjSa!vZ:b!vZ7b!vZ<c!sU7c!sU,!sS0d!w/+b!w/1d!w/+a!w/JfQ1ofe!w/?d!w/-30!w/=e!w/830fc!w/8h!w/Se!v@7f!v@:g!v@+e!v@1g!v@+d!v@'!s]-h!s]+f!s]1h!s]+!sv&!vuBjQ1ofi!vu?h!vu/1!vu=i!vu91fg!vu8l!#apC!uJ+j!uc+h!uc1k!uc+!s?$g02ZZQ1sfj!u%/2!u%$g02[<S3!sc%@Q!s<%3Q1r!s1&2O2!uf&k!sc,!uc&qQ!s^+1sfl!sF1!w%EqQ1ofp!w%8f!vi9p!vi81sfo!tJ,fn!vu8s!vuB1!u?,m!u?2S34g011US35g0126S36g013>S37Q1ffog014DS38fpg015HS39!so$|Q1@!#_,$|Q1@Q2_!s9'2sa!s:&!#ky+|Q1@fm!sH+MC!s9&n!sP'F!s/,20Q1@!{b$3S3:O3!s$/g015eS3;!s0$6lS3<p,1tg02[_!sd$!uO%!uM&=Q!s%-O6S3>g018:S3?O4S3@O3S3Ag019>S3Bg01MZS3Cg01:FS3Dg02]!#|[$;O1S3Eg01>PS3Fg01;8S3Gg00ZgS3HQ!s%~!s%6g00[FS3IO1O1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3og01<@S3pg00oeS3q!#d#%O2S3rO2S3sQ3pQ1FO1O4S3tQ20Q36O1g01RIS3u!xY$LfnQ!s_'2S3v!s;$zQ1@f0!xn&wi221z!{i$2g01?XS3x!zp%\O2Q1K!$,S$!s4&!s1$26!sF+!#80&!s+%Q3x!{?%27!sS'!#A%$2S3y!sc'!sA+Q28!se21ni236__sat9pB2123i247!s6$10!s7$4S3zg01@IS3{p-0!|a$0g01@eS3|!uq$AQS3}Q!s3&B1S3~Q1@f1O2S40g01BOS41!|H$g01BmS42g01CQS43!s;'D<S44g01D[S45Q45g01E;S46g01F?S47Q!sQ&Q44Q!sG$Q!sB%cS48Q1@g01d2S49!s1%HXS4:!w:$3O2S4;g01GNS4<!}=-O2S4=!}`$KES4>Q!sC&FO2S4?O4g01I;S4@O7S4Ag01J?S4BQ45O1Q42!tZ:E[S4C!sB7Q!u59Q!u0$Q4=g01H1S4DQ4;O4Q!tC%Eg01I[S4F!s`7f3O6S4GO7S4HQ!tf+!t3>g01SjS4I!t>$;!uc&!z_+O3S4JQ4>Q4?!tN+KO8O8g01Kl!s|,6O2S4Lg01LNf0f2g01M@S4MQ1qQ3CO2S4N!{K$qg01N:f0f2O2Q3CO3dg01Nf!v~%f1O3O4S4Oi254__ff!yw$5i268__varmap!s8$6i275__wit!s5$7i284__x1!|@$8i294__p!s4%9!zQ&!#9;'0!#9;24PQ1AQ1Df2O2S4Q!sP'Lf2!}\-4R!sS&S!|+/pB1128!s+$9f0Q1Bfp!#~=,fpf2fnO4S4Ti2:7__arith!u$$:i2;;liafast_de!uL%;Q26Q3v!#pe%3EO2S4UO2S4Vg01SGS4WQ3vQ4UQ3zQ!|y-!|g$Q!|o&Q40Q!|[&!zJ:Q4AQ!zlAQ!yN/!zrW?Q4DQ4J!yE&!sSBJg01U0S4Xg01TMS4Y!s<$!}#%OO2S4ZQ1<O3!ss&O7S4[O8O8Q4LQ4O!y6%!y&%!xy%!xq%!xi04PQ4Q!xR$BQ1FQ4RO2g00;0S4\Q4RQ4U!#622!xE/Q4T!wx%!wi%O3O6!y8&4V!y%&]e!s8%g01P;S4^Q3@Q3sO2Q!s1&!#8^%!|X$_eQ!#@'%!sA$tO4eg01X6S4`Q36Q3AO2S4aO6g01XWS4b!sQ+1|!sF$!#9H'O3S4cO4S4deQ4dg01Y^S4e!sJ$!t-$pQ38fqQ!#A%[n!#A%4oQ!#@c2Q3;O3Q3>Q3?O4S4fO3S4gQ4cf0O4Q!u3%pQ4fQ!tx%heQ4hg01ZlS4i!#G:+rQ2WO2S4j!#uj4rQ2]O2S4kQ2`O3S4l!sD3bO2S4m!#g,-S4n!sK3dO2S4oQ2gO3S4p!sD3jO2S4qQ2lO3S4r!sD3nO2S4s!#U~-S4t!sK3pO2S4uQ2rO3S4v!sD3tO2S4w!sD&x!sD3uO2S4yQ2wO3S4z!sD21~O2S4{Q2Ofp!tJ%|!sf3SO2S4}Q2Ofo!sH%~Q3{O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2fXQ4iQ4lQ58fT!s1$nQ57fP!s1$pQ56fL!s1$rQ55fH!s1$tQ54fD!s1$vQ53f@!s1$xQ52f<!s1$zQ51f;!s1$|Q50f7!s1$~Q3{f6Q1nO4!s$7!uS,4jQ2O!|O$8fr!{+]o!{+5p!{+B59Q3FQ3GQ3hO1S5:Q3pQ2ZO!vh$;O2O!#[q/4k!tu&59!sY$iO1S5<!sL4m!sL1mO1S5=!sL4o!sL-FQ!tH&e!tH%>!sT4q!sT-pQ2kO1S5?!sL4s!tH1jO1S5@!sL4u!tH7q!tH%AO2O1S5B!sW0wQ!s72y!sh/g02ELQ5>Q2vO2Q5?O2S5C!tC4{!sY-o!sD4}!u/1lO1S5D!sL&3{O2!s$7S5EeQ5Eeg01[GQ59frQ1|g01\OS5F!#7G$\oS5GO2S5Hg01^7S5IQ1@Q5GQ2VQ5;O4Q1|Q5HQ!s=,\Q5<!s=6aQ5=!s=6cQ5>!s=6iQ5?!s=6mQ5@!s=6oQ5A!s=6s!s=9IQ5C!s=51}Q3o!sT6RQ5DO4Q20Q5H!#Q`$!s$5S5JO3S5KeS5LQ5KQ4i!w^$KQ4\!$:3:!s%~!s%d;O1O1S5MO!$6{25N!s93!sI5O!sIC!s$AS5PO1S5QO2S5RO2S5S!vi$!#?q&2_O2S5TQ4\Q2_Q!sM%UO2S5V!sM&3y!w;$2sa!sD&WO2S5X!sk0!$D^,5YQ4\!$D^09O1S5ZO2S5[O2S5\!sa/fpO2S5]Q4\f!$K21!$8b$=!uA1^O2S5!u$$`!sl/!#<i$2S5a!tz%MCQ!sQ%bO2S5c!t?0qO2S5dQ4\fqQ!td%eO2S5f!uG1FO2S5g!uA$FQ1CQ5NO1S5hO2S5iO2S5j!sU&!sJ/12Q5!$;:$5kO2S5lO2S5m!#;R%nO2S5oO2S5!uh$!tT$rO2S5sO2S5tO2S5u!{M$KQ5R!#H,b!#GX\!#OG'5vQ4GO7!#HT'5v!#FoHS5w!#L]&!w8'0O2S5xf1O2Q1G!#F]4S5yf0!sQ$!$Z}:!$E:-O1S5zO2!$Oo$5{p,1SfkO3!#GG-!v\zG!v_B!#Qs05zO2O3!vr$!#Jm$ZQ10!$C&$3S5|!w,+}!w&-!t-A;Q4X!t''!}?$~!sk'60!#KSO1Af1!w6%f0Q!vk,61O2Q4\f1!t,$!#Pl8K!w67O4S62Q4iQ5VQ5t!s/$TQ5!#P2+!tE'!#J`$|g01^WS63g01_CS64!#;\$_lS65Q1@Q3JO2S66Q!s?$Q!s:&HQ3IO1O2S67!s9'IO2S68O3S69O3g01`US6:O2!x_'O3S6;Q!#[:+aAS6!#VT$~Q1@f2O2S6=f!s@$_S6>!w<$O4!y2Z5vQ!#XW94O6S6?!xR/!}in!#[v'!|7+h!|3+6@O2!z<$!#\V$!$gY%2S6A!yL+B!u';5O6S6C!zWL!#3@$!{e'6AO3S6D!t4+E!#S1Di2<4__x!#k7$<!zj%i2=4__p!s:%=!y\1AQ5xf!#{,&BQ6!x=$f4!#ax'1Lf2f3O2S6F!#S\;<!{;%!s+$=f0!#4\&LQ!$Q6&g00oHS6GQ1bg00;LS6H!$mQ-CQ1kO1S6I!tU+!#j^&!sN,!tk$!s4&Q1!zo$JO!z8$KQ5{!t8+!|b%p,3HttO6!#4x7!uv1!|W&Q63!|41KO2S6L!s:'!|Q&g01b=!s-&!#]z$bO2Q67O3Q68O3O3S6MO3Q!|J1!#6,'!|B%6=f!s1+!|9%f3!|W&!w,$NO4S6O!|M\6CQ!#5^0!|2Q!{'96O6S6P!|gY!{2$6Ag01cOQ!|x,bO2!|^'PO2S6QO3!#81%!v9%IO2!{]+R!tHY=Q4DQ6Q!sm+S!uU;7O6S6TO7O7!}^K6DQ4XQ!#9+,U!#][I<i2>4__x3!s4$>!#9B%!}N$i2?4__p!s@%?!zg7Af3Q6!{r$Af5!|t+f2Q!|h$f!$-,$!|T5f3O2f6!#Mj$Q4\Q6F!#:40!~'7>!~1/!s+$?f0Q6J!#3&$Q!$\G,6VQ1K!}Q,!}?88!#;%0Q4iQ5XQ5sQ4iQ3yQ5W!}S9!#9k+!|?'!|P'2!|J'O4S6Wf1!s5/X!#CYw!#8n1!s%$2>!#B$,6Y!#8s/7O2S6Z!y6+[Q!#:X]6C!u&Y9!vL$Z!u3&2:!#A|'!#Ep'6\Q6P!{]05v!{0K!zz/!zr:!#9I$Yf1O2!#9Z%f4!zZ'sf2!ta$!sC$5!#8W$BQ1Ff2!#9^H!zS+2@Q29Q2!$n8&2safefiO7!#8KD!yv/!yL[6?!#30AZQ4DQ!#E{+6]!xuv6P!#FnDD!x~4?O2!#kO'S6^!xu060!xuof2!%+9%!%$Y&!xu$f5!s<&!xy$?!#[=&Q4\f2!#4PD!xu4;Q29!z-%!xx$O2S6_!y&?!#46%\Q5r!s/$YQ5[!#P;~!#P;:!wS%G!#3D%!}Q'!#P@X!#P=/2Gf0!|n%!#P:7f0Q2J!#V\'fc!#O_~!#O_K;!#>A+2IO2S6`!v-&!#OAWZ!#?',a!#O>Vf0!tU$!#O3'ZO2S6b!vj9H!vj<O4S6c!yz$`Q5q!s/$]Q5_!w%%Q5wQ!#Td%frQ1IO2frfp!wS~!wSX1!#Bn+!wPX^!wP-d!wPZ1!wP/^!#S]:BQ1Ffr!vd7O4S6e!wD$cQ5p!s/$aQ5b!wM2!#^3&!$|W+!s6$p,3Hm!xF2S6f!#TG5!#@D:!#Ic%2Q6WO4!#@A-!#9py!#?o%YO2S6g!|e-M!wQ-h!#:'_!xlE6g!t9+i!#9T-d!#9TW!#9K8!%$~$!#9K$4\f1f!#9<-^!#QkK5aQ2L!xd+!xb$fb!xd&!#PW/!#9-%fQ5o!s/$dQ5e!}WcH!#88`!#I_&!#8=A1Bfs!#h--6jfsfq!{:3k!{w&!$,db!#6pD!y>$PQ!#6O0f0fsf5O2!w96jQ5n!s/$gQ5ig01dU!uy$Bg01eC!s1+f8O3Q1FO4S6lQ4Mg01f]g01gCO2S6m!sq&mQ3{!sq'lQ6lQ!s@$!#zg$S6n!#zf5!#eX%g01giS6oQ38fs!#zh\pQ!#zh3q!#zhA6pQ3hO2S6q!#O,%qQ5Q!{a&!tm+Q6oQ6pQ3iO2S6r!sO&r!sO>jO2S6s!sO&s!sO>kO2S6t!sO&t!#<J$!sO8lO2S6u!sO&u!#8I$!sO8mO2S6v!sO&v!sO>nO2S6w!sO&w!tI>HQ3nO1S6xO2S6y!sW&yQ5h!sW=6xO1S6zO2S6{!sW&{Q5k!sW$!#z76S6|eQ6|eg01hmQ6!x6$5Fg01j6S6}Q1@O2S6~Q5IQ!s4$Q3hQ5QO4S70Q1|Q!s@0i!s@&1!s@4j!s@&2!s@4kQ5ZO4S73!s@4lQ5^O4S74!s@4m!s@&5!s@4n!st&6!s@36xQ5hO4S77!s@4zQ5kO4S78Q20Q6~O1S79!#yk57:O2S7;eQ7;Q4iQ!#4Y+FQ!$LZ$Q!$LE0Q3If0O8S7<!wL%7<!w}&S7=i2@1x!~|$!sl%!srE!#iZ$!sw%>!sw&>!sw+?!sr%S7!suKJ!sp%A!sp&A!#?q%S7B!sp'C!spJK!sp%D!sp&DQ1CQ5MO1S7E!sx%F!sx'G!sxJL!sx%H!sx&H!u\+I!sp'J!spJM!sp%K!sp&K!tj$OO1S7L!sx%M!sx'N!sxJN!sx%O!sx&O!tj+P!sp'Q!#wy$7RO2S7SO2S7TO2S7UO2S7VO2!#eB$jUS7WQ3=f0O2S7XQ7=epB012@Q4iQ7@Q7VQ1@Q7XQ7?!s?/CQ7U!sg%km!sd&Q7B!sH/GQ7T!sH%m4!sH+F!sH/JQ7S!t''I!s?/NQ7R!sa%nLg00<_!s3%o3!#Iy%0O3Q7LQ1nQ3{!#<63!#D%%!#<;+!#m&B!#Gn&!wP$!#P/&!#<I8Q!#|2$7LO2f!$NP$:i2A7!$E4%!s7$AO3Q7M!uD/Q!#>/%7Wg020Q!u:+2Q7P!sN'1!#;\6!xr,g021dS7YQ38fu!#;_\r!#;_4s!#;_A7Z!#3C$3S7[!z$&[!z$&!#3;87YQ7Z!#3',3S7\!s_&\!s_GJ!sZ%]!sZ&]!~m&!sZ@K!sZ%^!sZ&^Q!~O%!sZ@L!sZ%_!sZ&_!tjGM!sZ%`!sZ&`!yI%!sZAN!sZ%a!sZ&a!t61!#;L2S7beQ7beg022iQ38ft!x\]q!x\5r!x\A!#:-23IQ5h!s=6!xK%!sB9JQ1I!s=6KQ7E!s=6L!sk9MQ7L!s=6N!sT%!#;Z32S7ceS7dQ7cQ1ng02:IQ1fftQ7ZQ20Q5Fg025:S7eQ1!%BK$7fO4S7geS7hQ7gQ4`Q5F!s%$G!#?K$7iQ6}O2S7jQ7jQ5FQ!s7$p-0f0!sM+p-0f1g02;R!$fQ%5IQ1=Q6}!%BX$!$B/%{!x-]x!x-5y!x-Af1O2f0O2O1f2O4O2i2B1yi2C1si2D1kn200112B00012112C12Di2E1ai2F1n!sD&E!sD'B12FpB012EO2g02=bS7k!u`&38fv!uN]s!uN5t!zVB20Q7jO1S7lO3S7meS7nQ7mQ4MQ3}!s@&oQ7lO2S7pQ1zQ7og02>hS7qQ1fg02^:S7rQ3RQ3!t@%qQ3CQ20Q1qO1O3S7s!s3$?Q5GO1O1S7tg02ALS7uQ1mQ5JQ7:g02BXS7v!ujZt!uj5u!uj4O2Q7fO5S7wO7Q!ua%xdQ7xg02C8S7yp,2fxQ1fQ!uB%7sQ7t!tl%Q7f!yE,!tfOu!tf5v!tf4S7zQ3;!wS%Q1mQ1ofwQ1pg02DCS7{Q3pQ1uO1S7|Q1|Q5GQ3G!#3#$!s4,!$/>%!s9/J!s40K!s40L!s40M!s40N!s40O!s40P!s4+5@!s=-R!sK0S!sK,A!s/'D!s84C!sX-X!sf0Y!s40Z!s40[!t&,>!s=-]!sK,r!sF'<!s/';!s/'=!s/'?!sa-c!t-0d!s40e!s40f!s40gO1Q20!{8%3!s$aS7}Q20g02FTS7~O1Q3HQ6zO1S8!#N6&!#N?'!#N-'!#Mu'!#Md'!#MS'!#MB'!#M1'!#Lx'78Q!#9y5k!#9y=!sB7J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=%!#U+6!s$cS8!~O$7e!~W&FQ7eQ7eO2O1S82!sA3jQ5G!sA%3O9S84Q4c!#=s%4M!#Ag$GZS85Q3}!$d1$2S86Q5IQ!s9,Q!s[$O4S87O2Q1zQ86g02HcS88!#:B+3C!#:E%!#<9,Q!#<4$7z!#;6&89Q!$e@&8Q87O3dQ4Ng02IdS8:Q16f0O1Q16f1O!%kA$zQ16f2O1f!#Op$1!$g7$2JBS8;f3f2O2Q!s/$!$g-$8<!#d0$!sN%Q8;!%tO$!s/%0O2!sh&6f3O1!sA$!%%V%S8=Q8<!sB&4O1!t$$!sB&g02Jlf2!tO%f0n20!%'&&12!s-%0i2G2b!$=l$Gi2H2b!$p2$H!s+$FS8>Q!uR48!#|_$G!s+$H!s+$FS8?f0Q1<Q1oQ2OQ1mO1S8@Q4MQ1@Q1m!w@%!uM$!sK%!uO$Q1<Q8@O2O3dO4i2I1HpB212IS8Af6f5f4f3f2Q3uQ7oQ7l!s+$!#Ca,y!#Ca\vQ!#?53w!#PoA8Bf0O3i2J1l!v9$JS8Cf1Q7q!y[689O7f0O6ON!%/~-g02KPS8DQ8Bg02LUS8EQ84O1S8F!y6%AQ1y!vE$qQ!%{:$2MYS8Gg02NaQ5Jg02OiO2S8HQ8!%1b$2!yN$I!$^^%!%/b${!ye'J!#jo,0!tM%PlS8KQ1ffxQ8BQ84O4!%1b7yQ1ofxQ1pO5S8L!%1e,!$_e$!u5$R0S8M!u5&NO2O1g02S2S8OQ8Bfxg02T9S8P!sG&QO3!%2'%!#PL$!v_$1O!%;608DQ38fz!xC]w!xC5x!xCCRQ!wC0!vj2|!vj'S!vj2Q!ve%yQ8R!ve=zQ1ofy!ve&T!ve5RQ!vX%Q8OQ8RfyQ!vF:!%6ZC{Q1ofz!t7&U!%6]-v!s=&O!%6D4y!${:+fxO!%6D6}!%6D6S8VO!%:>/!x&-|!x&]y!x&5z!x&CW!x&@~!x&'X!x&9{Q8W!x&=|Q1of{!vq&Y!x&5W!x&/Wf{!x&5!v5,}!v5]z!v55{!v5CZQ8Ff1!v564!#9a$Q24p+0!%0;$O3S8[!v>9|Q8Z!v>=}Q1of|!v>&\!s=+1!v>'Z!v>/Zf|!v>3!{:C!tp$Q1of~!t2&]!{=1~!{=;}!{=-|!{=7p+01B!{@9^!{@0!x'$!tV%!x-\|!x-5}!x-C_Q8Ff3!x-86!x--C!x-'`!x-8!u/&!u7$A!u7]}!u75~!u7Ca!yM<!t[%1o!xL&!xG$b!xG+4!yS'a!yS/a!sS%!yV4!v;47!v;-D!v;'c!v;<A!v;&B!v;]~!v;4!w<&!v>Ad!v>@B!v>&A!v>&e!v>+5!v>'d!v>/d!sS%!v>0!|lGD!t6&C!t6&f!|o0!s@,!|r5!tt&!|u'!tN$!|x;!&HT$8g!|{5h!#9=0!x:19!#Fx$gO3S8i!x1<!}W'E!x1\!uA&!x46C!x4Cj!x4@E!v|&D!v|&k!v|+8!x4'j!x4/j!sS%!x42!ub-E!ub&F!ub`C!ub8D!ubCl!ub@F!ub&!&5L$S8m!ub+9!ub'l!ub/l!sS%!ub-!znGH!t4&G!t4&n!zn4G!zn>F!zn1E!zn;J!#8h8o!#8h0!w['G!w[&H!w[`E!w[8F!w[Cp!w[@I!vM&H!vM&q!vM+<!w[&!u1%I!u1`F!u18G!u1Cr!x}/r!tu%!x}0!uJ9J!uJ&!&/u$S8s!uJ+=Q2O!#fZ$8t!sH,O4S8uf0!#zY&!s{-!sa3!v,+J!v,`G!v,8H!v,CvQ7|!v,+!{1$IQ20Q7~O1O3S8w!v5BK!v5&J!v5&x!uR+>Q!v,%!s@%O4!{=%ef0O1Q8uQ8>Q!#Td'vQ8t!#T\&u!#T\2v!#T\+t!#T\%!#TW$!|M&!&O;%u!#u'$U<S8y!s7%O2dO3Q8tO3Q3uQ1=Q8t!sV$!u?9M!u?&L!u?&z!u?+@f0!s?,O4i2K1b!xE$KS8{f1Q1vf0O6!s~;L!s~&K!s~&|!s~+?!#3A%!s@%O4g02U_S8}!#4<CN!sy&!&/C$S8~!#4<3M!#4<=!&0I-9!uP$K!#4?:!&/u7S91!#4?&!%;l$!{B0!vU-!tZ&L!tZ1@!tZ/K!tZ/2!yD$O4S93!t]14fB!#B=,O!tc5S94O2S95f0Q4iQ93Q94Q!%2C%!sh'@!%Bs$96Q2[O3S97!sD3]O2S98!%Bv$99!sD3bO2S9:!%Bv/9;!sK3dO2S9<!%Bv$9=!sD3jO2S9>!%Bv$9?!sD3nO2S9@!%Bv/9A!sK3pO2S9B!%BX$9C!sD3tO2S9D!sD&E!sA0uO2S9F!%Bs$9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9N!#Fc%!si,1~O2S9OQ2OQ92!tm%P!t10SO2S9QQ2O!x4%!sH$RO2!wW$7Q9N!}:&!x2%M!&>2$1=!si%f0!w\$!|c%frQ96f8Q2W!~q$qQ1{Q2WQ21!$+,%6!sy$9Q9M!sy3]!sy2`!sy+nQ98f8Q2]!sy-]!sy3;Q9L!sy3b!sy2!xn,!t$&jQ9:f8Q2b!t$-b!t$3=Q9K!t$3d!t$2g!sy+fQ9<f8Q2d!sy-d!sy3?Q9J!sy3j!sy2l!sy+bQ9>f8Q2j!sy-j!sy3AQ9I!sy3n!uv6!z]%!t$&^Q9@f8Q2n!t$-n!t$3CQ9H!t$3p!t$2r!sy'S9SfZQ9Bf8Q2p!s|-p!s|3EQ9G!s|3tO2Q9SfVQ9Df8Q2t!sf-t!sf/!s]2u!t[2w!uV+UQ9Ff8Q2u!sp-u!sp-O!%Ih24iQ9PQ9Rg02V9Q1=Q!|C%!#={'M!#={_J!#={7K!#={@g02VWQ7}!}{$O2O1!$0K$!s`&!%^V'1S9Tf<Q1~O1!uc$=Q9T!vK$!~E%9OQ9T!#<:'!sh+L!sh1U!yE1!#86%M!#86+!yR,!t3&2OQ90O1S9V!#>8%=Q9UQ9VO3eQ24fA!u+$f0O6i2L1ApB212!}]4S!ze4+01K!ze-PQ9Qf8Q2S!x5-S!x52Q93e!#9o$f:f1g02W[f1Q2!s%$4Nf0O5O2i2M2Hr!s{$M!s+$0O4S9WO4O4i2N3Hms!to$N!#@0$i2O4__rc!s4$O!sV$Ni2P4Hinv!s4$Pf1f0O2n211100001012!#p2%!sF$Ii2Q3Hf!t?%Q!sSER2H!&fk$R!sRC!s+$1!sL'0!sL-12@000i2S1e!u-$Si2T5Hacc!uQ%Ti2U4Hac!uK%Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!sk%Yi2Z4Hsc!$Ce$Zi2[3Hs!sx%[i2\2C!#B?$\f0O1g01ObS9XQ34O1Q35!%\E$Q3BQ22Q3DQ!%n`/9Y!#u|&!y9$@Q!%nL$9XQ3wO!#sc$2!$^%`g01JaS9Z!$\'9O6S9[!$bpC!$^l+!so;KO6!%aLSg01OES9\!#wA%9]Q4QQ4SQ!s8'!s+2!$_?'!%aI1Q4VQ!%eq7!#4d$!%31/LQ69!%2N3S9^!$gg2!$ga%!$gw;=O4!%%I-O4S9_!$`8B!w-F!$hF^2QO2S9`Q4DQ!$qz,S9a!%3`ZE!$nkF9!t9'S9b!$iQ-[O8!$h@Q!wz+9]!%0G$1Bf2!$rk%S9!%L5$!$eO+2O2!sG$f3O2S9dO!%0P'FQ1Lf3!%mP,9e!$H4$9e!%h88!ys1!$hs%!$se1pf2f`fn!$he13O6Q9XQ4]O1e!s/$_O1!%h,/9YO4eQ4aO6Q!%gp3!~X,O3S9fO4S9geQ9gQ!%gk$4gQ9f!%fE2!sM%heQ9hQ!%Uq'5SQ5uQ!%EZB!{y-@Q!{V5!%;%,Of3!{?/!{<D!~o:!%/ND9`Q4=O3!%u1/O6S9i!zoZ5vQ!%C>0!$~qm=!{R2jQ6P!$r$\BQ6T!$qS-E!|;%!|=N!%9~/!s+$!%9v7!%vr&2!#@^+!&3H$!#6s+k!|G$G!%Do$!|q04!%9{$S9!%ld$BQ6@!s:$8O!%EA,4f5O2S9m!|e:!|k7!%:H9KQ6jQ5{fs!%:005fkfq!%:4%:!#8E/!{D1!uo1!#8H4!%DS$LO2Q!%CxP!#8H/4!%C~%4O2O4f4Q6N!|1H!{8[6P!%DI^9j!y}1!{vR!%BX88O6S9n!u#<!%D#;!%CR<9O6!%CO1!%Bz$!{vQi2]4__x4!s4$]!|+5i2^4__p!sF%^!yL=!|@'3!|@;!%5]&Q1Lf1!%V?+!|L4!{}$of7!s?$f!',e'Lf4!%D'%!%<0$!%D'&9of:!#IS$Q4\Q9m!%6M6!|aC]!|g5!s+$^!%D7$6VQ6jQ1Kfs!%D'9!|y/<!#;0/!%D/D!vg1!#BT4!%NT'8O3!#B_5p!%'H8!#BU2NO4!#:<-!%Du/9q!#:I|!#B@%UO2S9r!#:T8s!~B[[!#:T^!%OJ<6\!~\$!#;V~9r!#;V'tQ9nO7S9u!t<+!%Em$!#:sc!}e>!#:Y%BQ6Y!%XQ+Af6!|y'sf3!%F-$2O2f7!}Y'9of9O2S9v!#:b$f4!#:X`!|o,j!%FV'f!'6N$p,2saf5fefifqO;!#:ZJ!{r-!{9F!z5\CQ!%FW^!z5=TQ!%Eo1!u0;!yA,!%F9$!yA~!yA%f4!#Jq$!%FR+6Q1Af7!s<&!yE$!%FR+9vQ4\f4!#7-V!y7=;Q29Q6_!y7EO!%Fi,!%?p-!%;U7!%:s0!#I`A!#I[,!#@z&!#If/!%;-N!z<`!%:h\9t!#HL_TQ!%:y5!#HLu!z30!%;:%9lQ1Af8Q4\f3f!$6[$!y|%^!#Ggc5a!yy$Lfs!%;Z15fb!#=m$mc!#Gh0O!%;^6!%9D&!uD0!%AX,!#X6f!#W:[6CQ!#Ve/6a!x$R!%@#69]Q9c!#C]$9d!wW%3Q5Z!#V#H!wK%!%FE%!#D%%sO2!#V</sf5fcfq!%R'3!%:T3!%4X%Q!%1<%!$tj$!$t<$!$oB$!$o/&!$Rh21|Q1qQ22!$n},9wQ7tQ!$mL+9xdQ9xQ!$mG3!sN%!$mG,!$lF8Q!$lA%wO1S9yQ7}!$&S&Q80Q!$\S,!$\C,83O9S9zQ9!#|[&4MQ!$[v3!sF$O4S9{!#jl$86Q!$[q1!to%!$[U/9{!$[U$Q!$Wa8!$V&6!sl'!$V&6Q8DQ8BQ8EQ9zO1S9|!$Ux7Q8GQ8HQ9|O!$Ud'9}Q!$UP3Q!$UK,9z!$,_1!$U77Q8M!tG&~!$-W'BfxQ8P!s=%:0!$U$I8RQ!u209}Q!$SS?!tm5!$S?7!te-RfyQ!t]:!$9M;!$S'0x!$S'+!$R;:8W!u=5!$Pf>!u=5!$PR7!u=-Wf{!u=5!tL'ZQ9|!$O9,9}Q!$Nt?!tL5!$N`7!tL-Zf|!tL3!v[=!$NI/x!$NI+!$MV48_Q9|!$L:,9}Q!$Ku?8a!u26!$J?7!u2-!$J?%!u54!t@+!$Iz>8d!t@6!$HA7!t@-!$HA%!t@0!vM=!$H#/xp!$H#-!$G'49}Q!$Fo?8j!t~6!$E37!t~-!$E3%!t~2!$E3/8l!s~6!$CO7!s~-!$CO%!s~-!u|=n!u|4!$C5'!$B<<8p!td6!$@X48r!td/!$?6%!td0!sf/!$>t2wO1S:1p!$>t-:2!$>tJ8vQ9y!tI%!$==7!$<{/!t4%!$<{6:2!$<{/xQ:1!$<{&wO!$<{1x!$<{':1!$<{=wQ1nQ!$<v%w!$<v$:1!$#b':1Q!$<#$x!$<#3!$;e0!$?H&!wq&!$;`9!$;F0!$=c&!sZ%!$:JL!$=C&!s^&5f0Q!#~V$!uV$!#~O%!s+$!#~G%!s+$P!#}>GQ!sLH!#~2c!tl$S!s+$!#x_$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s|$\f0O1n10212K12001021112S1112F!sN$K!s+$0i2_3P1!$&u$_i2`3P2!w#%`!tf+0!u49i2a3P15!s3$ai2b3P1!s`%b!$%NDc3P1!#c1$c!sSEd2P!#FU$d!vI7!sR1e3P26!s3$e!t#Ef3P2!s3%f!sSEg3P2!uc%g!tUEh3P2!vr%h!sSEi3P2!v'%i!tUC!ss?!$-_$j2H!$+U$ji2k3Hml!s3$ki2l2_!$w,$li2m4Hsp'!s4$m!xU?!sy%n4Hsa'!s4$n!sh'o3HS!sg%o!tbEp3HR!u7%pi2q2Hh!s2$qi2r5Hbits!s5$ri2s1!s@%si2t4!s?+ti2u1m!s1$ui2v4reg!s?%vo").
Qed.

(* ---------------- one walk step, +0x1550: m = heap[--h]; for m <= max_code, Len and opt_len, n-- ---------------- *)
Definition btCq3 : cfg := CFG FB [] [EVar 1%nat] [QL; QI] [].

Lemma q2_stepA : forall regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 1 <= h <= 573 -> 1 <= n < 65536 ->
  0 <= arr_get HP (h - 1) < 573 ->
  I3 regs MC bits n h ->
  let m_ := arr_get HP (h - 1) in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1550)) : word) m s6a_rom)
            (mkst R (if MC <? m_ then ((waddr! (AddrA.f_build_tree + 0x1550)) : word)
                     else if n - 1 =? 0 then ((waddr! (AddrA.f_build_tree + 0x150c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x1550)) : word)) m' s6a_rom)
    /\ GI2 m1 m' (if MC <? m_ then DL else if arr_get DL m_ =? bits then DL else arr_set DL m_ (wrap16 bits))
                 (if MC <? m_ then OL else if arr_get DL m_ =? bits then OL
                  else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_))
    /\ (if MC <? m_ then I3 R MC bits n (h - 1)
        else if n - 1 =? 0 then O3 R MC bits (h - 1) else I3 R MC bits (n - 1) (h - 1))
    /\ (forall r : reg, reg_in r [5; 6; 10; 11; 13; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL OL bits n h (HC & RDL & LDL & ROL) HZ Hbits Hh Hn Rm HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as (((P24 & P23 & P25 & P20 & P26 & P9 & P14 & P12 & P15) & P22 & P13) & P16 & P10 & P11).
  assert (Vh : hv HP (h - 1) = arr_get HP (h - 1)) by (apply hv_get; lia).
  cbv zeta. set (m_ := arr_get HP (h - 1)) in *.
  destruct (Z.ltb_spec MC m_) as [Cm|Cm].
  - run btCq3 VBq 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1)))] I3P
        [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
    all: try vclose.
    exists R, m. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
    split; [oregs HR Hfr | bt_fr_weak Hfr].
    all: try oclose.
  - assert (Rm' : 0 <= m_ < tsize t).
    { pose proof tsize_elems as Hte2. pose proof elems_range as He2. lia. }
    assert (Vh' : hv HP (h - 1) = m_) by exact Vh.
    assert (Vd : pb DL m_ = arr_get DL m_)
      by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
    assert (Vf : pb FC m_ = arr_get FC m_)
      by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
    assert (Vd' : pb DL (hv HP (h - 1)) = arr_get DL m_) by (rewrite Vh'; exact Vd).
    assert (Vf' : pb FC (hv HP (h - 1)) = arr_get FC m_) by (rewrite Vh'; exact Vf).
    pose proof (RDL m_ Rm') as Rd. pose proof (RFC m_ Rm') as Rf.
    destruct (Z.eqb_spec (arr_get DL m_) bits) as [Ce|Ce]; destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
    + run btCq3 VBq 40%nat [false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
      all: try vclose.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: try oclose.
    + run btCq3 VBq 40%nat [false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1))))] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
      all: try vclose.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [exact RDL | split; [exact LDL | exact ROL]]]|].
      split; [oregs HR Hfr | bt_fr_weak Hfr].
      all: try oclose.
    + run btCq3 VBq 60%nat [false; false; false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
      all: try vclose.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: try oclose.
    + run btCq3 VBq 60%nat [false; false; false; false; false; false; true; false]
          [RVal (ELit 0); RVal (EApp1 2 (ESub (EVar 36) (ELit 1))); RVal (ELit 0);
           RVal (EApp1 1 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (ESub (EVar 36) (ELit 1)))); RVal (EVar 40)] I3P
          [S; T; sa; ML; h; MC; bits; n; OL] FC DL HP DP BC.
      all: try vclose.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(split; [intros i Hi; rewrite arr_get_set; destruct (_ && _);
                      [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]
                     | split; [rewrite arr_len_set; exact LDL | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range]])
        ltac:(split; [oregs HR Hfr | bt_fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      all: try oclose.
Qed.

(* ---------------- the compositions (U's BuildTree6u_9 i3_loop / h2_loop) ---------------- *)
Definition CLOBQ : list reg := [5; 6; 10; 11; 13; 16; 17; 22]%bv.

Lemma gb3i_ok_SA : forall f X bits n h,
  gb3i_ok t MC (Datatypes.S f) X bits n h =
  (if negb (n =? 0) then
     1 <= h <= 573 /\ 0 <= heap_get X (h - 1) < 573
     /\ (let '(X', n', h') := GenBitlenModel.GB3i t MC X bits n h in gb3i_ok t MC f X' bits n' h')
   else True).
Proof. reflexivity. Qed.

Lemma q2_innerA : forall f regs m1 m DL OL bits n h,
  GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 1 <= n < 65536 -> h <= Z.of_nat f ->
  gb3i_ok t MC (Datatypes.S f) (W DL OL) bits n h ->
  I3 regs MC bits n h ->
  let '(X', h') := gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n h in
  exists R m' DL' OL', X' = W DL' OL'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1550)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_build_tree + 0x150c)) : word) m' s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC bits h' /\ 0 <= h' <= 573
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros regs m1 m DL OL bits n h HG HZ Hbits Hn Hf HOK HR0.
  - exfalso. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in HOK by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). lia.
  - rewrite GenBitlenModel.GL3i_step. rewrite gb3i_ok_SA in HOK.
    replace (negb (n =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
    destruct HOK as (Hh & Rm & HOK). rewrite bt_heap_get in Rm.
    rewrite (GenBitlenModel.GB3i_flat t MC ds FC DL HP HL HM DP BC OL SL bits n h) in HOK |- *. cbv zeta in HOK. cbv zeta.
    destruct (q2_stepA regs m1 m DL OL bits n h HG HZ Hbits Hh Hn Rm HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
    destruct (Z.ltb_spec MC (arr_get HP (h - 1))) as [Cm|Cm].
    + specialize (IH R1 m1 m2 DL OL bits n (h - 1) HG1 HZ Hbits Hn ltac:(lia) HOK HR1).
      destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL OL) t MC bits n (h - 1)) as [X' h'].
      destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
      exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + set (DL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then DL
                  else arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) in *.
      set (OL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then OL
                  else wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))) in *.
      assert (EX : (if arr_get DL (arr_get HP (h - 1)) =? bits then (W DL OL, n - 1, h - 1)
                    else (W (arr_set DL (arr_get HP (h - 1)) (wrap16 bits))
                            (wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))),
                          n - 1, h - 1))
                   = (W DL1 OL1, n - 1, h - 1)) by (subst DL1 OL1; destruct (_ =? bits); reflexivity).
      rewrite EX in HOK |- *.
      destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
      * rewrite Cn in *. rewrite GenBitlenModel.GL3i_done.
        exists R1, m2, DL1, OL1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|].
        split; [exact HR1|]. split; [lia|].
        intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
      * specialize (IH R1 m1 m2 DL1 OL1 bits (n - 1) (h - 1) HG1 HZ Hbits ltac:(lia) ltac:(lia) HOK HR1).
        destruct (gen_bitlen_loop3i (Datatypes.S f) (W DL1 OL1) t MC bits (n - 1) (h - 1)) as [X' h'].
        destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
        exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

Lemma q2_loopA : forall f bits regs m1 m DL OL h,
  Z.of_nat f = bits -> GI2 m1 m DL OL -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  gb3_ok t MC f (W DL OL) bits h ->
  O3 regs MC bits h ->
  exists R m' DL' OL' h',
    gen_bitlen_loop3 f (W DL OL) t MC bits h = W DL' OL'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1514)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_build_tree + 0x1624)) : word) m' s6a_rom)
    /\ GI2 m1 m' DL' OL' /\ O3 R MC 0 h'
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros bits regs m1 m DL OL h Hf HG HZ Hbits Hh HOK HR0; [lia|].
  rewrite GenBitlenModel.GL3_step. cbn [gb3_ok] in HOK.
  replace (negb (bits =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite !bt_bl_count_get in HOK |- *.
  destruct HOK as [HOKi HOK].
  pose proof ml_rangeA as Hml. pose proof (RBC bits ltac:(lia)) as Rb.
  destruct (q2_outerA regs m1 m DL OL bits h HG HZ Hbits Hh HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - rewrite Cz in *. rewrite GenBitlenModel.GL3i_done in HOK |- *.
    destruct (q2_latchA R1 m bits h Hbits Hh HR1) as (R2 & Hms2 & HR2 & Hfr2).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR2.
      exists R2, m, DL, OL, h. split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG|]. split; [exact HR2|].
      intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R2 m1 m DL OL h ltac:(lia) HG HZ ltac:(lia) Hh HOK HR2)
        as (R3 & m3 & DL' & OL' & h' & E3 & Hms3 & HG3 & HC3 & Hfr3).
      exists R3, m3, DL', OL', h'. split; [exact E3|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG3|]. split; [exact HC3|].
      intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - pose proof (q2_innerA 573 R1 m1 m DL OL bits (arr_get BC bits) h HG HZ Hbits ltac:(lia) ltac:(lia) HOKi HR1) as HI.
    change 574%nat with (Datatypes.S 573) in HOK |- *.
    destruct (gen_bitlen_loop3i (Datatypes.S 573) (W DL OL) t MC bits (arr_get BC bits) h) as [X' h'].
    destruct HI as (R2 & m2 & DL1 & OL1 & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2). subst X'.
    destruct (q2_latchA R2 m2 bits h' Hbits Hh2 HR2) as (R3 & Hms3 & HR3 & Hfr3).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3]. rewrite Cb in HR3.
      exists R3, m2, DL1, OL1, h'. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG2|]. split; [exact HR3|].
      intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (IH (bits - 1) R3 m1 m2 DL1 OL1 h' ltac:(lia) HG2 HZ ltac:(lia) Hh2 HOK HR3)
        as (R4 & m4 & DL' & OL' & h'' & E4 & Hms4 & HG4 & HC4 & Hfr4).
      exists R4, m4, DL', OL', h''. split; [exact E4|].
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
              eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)), (Hfr2 r Hr).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End H2.
End Walk.
End FXG.
