(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 3ace07f3846bc20a15d354de584abfeb *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 16: gen_bitlen's overflow fix-up, phase 1
   (+0x1268 .. +0x14e4; U's BuildTree6u_8): while overflow > 0, find the deepest non-empty level below max_length,
   move one leaf down, and count the overflow down by 2; the blocks and their composition against
   GenBitlenModel's gen_bitlen_loop2 / bl_adj. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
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



(* the low 32 bits set, or'ed with a multiple of 2^32 *)
Lemma lor_lo32 : forall b, 0 <= b -> Z.lor 4294967295 (b * 2 ^ 32) = 4294967295 + b * 2 ^ 32.
Proof using S sa.
  intros b Hb.
  assert (H0 : Z.land 4294967295 (b * 2 ^ 32) = 0).
  { rewrite Z.land_comm. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_mul. lia. }
  rewrite <- (Z.lxor_lor _ _ H0). rewrite <- (Z.add_nocarry_lxor _ _ H0). reflexivity.
Qed.

Lemma blc_set_rangeA : forall BC i w,
  (forall q, 0 <= q < 16 -> 0 <= arr_get BC q < 65536) ->
  forall q, 0 <= q < 16 -> 0 <= arr_get (arr_set BC i (wrap16 w)) q < 65536.
Proof.
  intros BC i w RBC q Hq. rewrite arr_get_set.
  destruct (_ && _); [pose proof (wrap16_range w); lia | apply RBC; exact Hq].
Qed.

(* the phase's constant registers: &bl_count[max_length] (twice) and its shadow byte, 2, -2^32, (max_length + 1) 2^32,
   and the values after it: &bl_count, the shadow base, sa, max_length, the tree, max_code, &opt_len, 2976, the frame *)
Definition H1C (R : bvmap 5 word) (MC FBa : Z) : Prop :=
  getr R 10 = zw (S + 2976 + 2 * ML) /\ getr R 16 = zw (S + 2976 + 2 * ML)
  /\ getr R 17 = zw ((S + ML * 2 ^ 1 + 2976) / 2 ^ 3 + 2147450880) /\ getr R 6 = zw 2
  /\ getr R 12 = zw (-4294967296) /\ getr R 13 = zw ((ML + 1) * 2 ^ 32)
  /\ getr R 24 = zw (S + 2976) /\ getr R 26 = zw 2147450880 /\ getr R 9 = zw sa /\ getr R 22 = zw ML
  /\ getr R 23 = zw T /\ getr R 25 = zw MC /\ getr R 20 = zw (S + 5912) /\ getr R 14 = zw 2976
  /\ getr R 27 = zw FBa.
(* at the phase's loop head, +0x12a4: the overflow *)
Definition H1O (R : bvmap 5 word) (MC FBa ovf : Z) : Prop := H1C R MC FBa /\ getr R 15 = zw ovf.
(* the scan's head, +0x12b4, about to read bl_count[b]: &bl_count[b + 1] (twice), (b + 2) 2^32 *)
Definition H1S (R : bvmap 5 word) (MC FBa ovf b : Z) : Prop :=
  H1C R MC FBa /\ getr R 7 = zw ovf /\ getr R 28 = zw (S + 2976 + 2 * (b + 1))
  /\ getr R 29 = zw (S + 2976 + 2 * (b + 1)) /\ getr R 15 = zw ((b + 2) * 2 ^ 32).
(* the fix's entry, +0x12f4: bl_count[b] = v <> 0, &bl_count[b] and its shadow byte, (b + 1) 2^32 *)
Definition H1F (R : bvmap 5 word) (MC FBa ovf b v : Z) : Prop :=
  H1C R MC FBa /\ getr R 7 = zw ovf /\ getr R 15 = zw ((b + 1) * 2 ^ 32) /\ getr R 19 = zw v
  /\ getr R 30 = zw (S + 2976 + 2 * b) /\ getr R 31 = zw ((S + b * 2 ^ 1 + 2976) / 2 ^ 3 + 2147450880).
(* between the two fixes, +0x1328 *)
Definition H1M (R : bvmap 5 word) (MC FBa ovf : Z) : Prop := H1C R MC FBa /\ getr R 7 = zw ovf.

Definition H1CP : list (Z * expr) :=
  [(10, EAdd (EAdd (EVar 32) (EShl (EVar 35) 1)) (ELit 2976)); (16, EAdd (EAdd (EVar 32) (EShl (EVar 35) 1)) (ELit 2976));
   (17, EAdd (EShr (EAdd (EAdd (EVar 32) (EShl (EVar 35) 1)) (ELit 2976)) 3) (ELit 2147450880)); (6, ELit 2);
   (12, ELit (-4294967296)); (13, EShl (EAdd (EVar 35) (ELit 1)) 32);
   (24, EAdd (EVar 32) (ELit 2976)); (26, ELit 2147450880); (9, EVar 34); (22, EVar 35)].

Local Ltac hregs HR Hfr := unfold H1O, H1S, H1F, H1M, H1C; bt_regs_of HR Hfr.
(* the phase's register values: or'ed halves, 64-bit wrap of the counter, constants *)
Local Ltac hclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => first [ f_equal; bt_nf; rewrite ?lor_lo32 by lia; rewrite ?(szwrap_small 64) by lia;
                    rewrite ?(szwrap_small 32) by lia;
                    first [lia | f_equal; f_equal; lia | rewrite Z.div_mul by lia; lia]
                  | apply bv_eq; vm_compute; reflexivity ]
  end.

Section H1.
Variables (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL MC : Z) (Fv FBa mc : Z).
Local Abbreviation W5 BC := (U FC DL HP HL HM DP BC OL SL MC).

(* EVar 32 S, 33 T, 34 sa, 35 max_length, 36 overflow, 37 max_code, 38 the frame, 39 b *)
Definition VBh1 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 16); (36%nat, 600); (37%nat, 600);
   (38%nat, 2 ^ 63); (39%nat, 16)].
Definition H1P : list (Z * expr) := H1CP ++ [(23, EVar 33); (25, EVar 37); (20, EAdd (EVar 32) (ELit 5912));
                                             (14, ELit 2976); (27, EVar 38)].

(* ---------------- the set-up, +0x1268 .. +0x12a4 ---------------- *)
Definition HHD : Z := (addr! (AddrA.f_build_tree + 0x12a4)).
Definition btCh1 : cfg := CFG FB [] [EVar 1%nat] [HHD] [].

Lemma p1_setupA : forall regs m1 m BC ovf,
  CI m1 m (W5 BC) -> LOCG m1 Fv FBa mc -> 0 <= ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  GLR regs MC FBa 573 ovf ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1268)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x12a4)) : word) m s6a_rom)
    /\ H1O R MC FBa ovf
    /\ (forall r : reg, reg_in r [5; 6; 10; 11; 12; 13; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m BC ovf HC HLG Hovf Hmc HFBa HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOCG_keep3 m1 m Fv FBa mc HAG0 HLG)
    as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P23 & P25 & P21 & P19 & P22 & P1 & P24 & P9 & P26 & P27 & P20 & P14) & P5 & P10 & P17 & P16 & P6
                     & P15).
  bt_run btCh1 VBh1 30%nat (@nil bool) [RVal (EVar 32)]
      [(22, EVar 35); (24, EAdd (EVar 32) (ELit 2976)); (16, ELit 4294967295); (14, ELit 2976); (9, EVar 34);
       (26, ELit 2147450880); (15, EVar 36); (23, EVar 33); (25, EVar 37); (20, EAdd (EVar 32) (ELit 5912));
       (27, EVar 38)]
      [S; T; sa; ML; ovf; MC; FBa; 0] (stF FC DL HP DP BC) RNG.
  bt_blk_nomem Hms ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
  all: try hclose.
Qed.

(* ---------------- the head, +0x12a4 .. +0x12b4: the overflow kept, the scan from max_length - 1 ---------------- *)
Definition HSC : Z := (addr! (AddrA.f_build_tree + 0x12b4)).
Definition btCh2 : cfg := CFG FB [] [EVar 1%nat] [HSC] [].

Lemma p1_headA : forall regs m ovf,
  H1O regs MC FBa ovf -> 0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12a4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x12b4)) : word) m s6a_rom)
    /\ H1S R MC FBa ovf (ML - 1)
    /\ (forall r : reg, reg_in r [7; 15; 28; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ovf HR0 Hovf Hmc HFBa.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P16 & P17 & P6 & P12 & P13 & P24 & P26 & P9 & P22 & P23 & P25 & P20 & P14 & P27) & P15).
  bt_run btCh2 VBh1 10%nat (@nil bool) (@nil (option expr)) (H1P ++ [(15, EVar 36)])
      [S; T; sa; ML; ovf; MC; FBa; 0] (stF FC DL HP DP (arr_make 1 0)) RNG.
  bt_blk_nomem Hms ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
  all: try hclose.
Qed.

(* ---------------- one scan step, +0x12b4: bl_count[b]; again from b - 1 when it is 0, else to the fix ---------------- *)
Definition HFX : Z := (addr! (AddrA.f_build_tree + 0x12f4)).
Definition btCh3 : cfg := CFG FB [] [EVar 1%nat] [HSC; HFX] [].

Lemma p1_scan_stepA : forall regs m1 m BC ovf b,
  CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 <= b <= ML - 1 -> 0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  H1S regs MC FBa ovf b ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12b4)) : word) m s6a_rom)
            (mkst R (if arr_get BC b =? 0 then ((waddr! (AddrA.f_build_tree + 0x12b4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x12f4)) : word)) m s6a_rom)
    /\ (if arr_get BC b =? 0 then H1S R MC FBa ovf (b - 1) else H1F R MC FBa ovf b (arr_get BC b))
    /\ (forall r : reg, reg_in r [11; 15; 19; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m BC ovf b HC HZ RBC LBC Hb Hovf Hmc HFBa HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P16 & P17 & P6 & P12 & P13 & P24 & P26 & P9 & P22 & P23 & P25 & P20 & P14 & P27) & P7 & P28
                     & P29 & P15).
  pose proof (RBC b ltac:(lia)) as Rb.
  assert (Vb : pb BC b = arr_get BC b)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  destruct (Z.eqb_spec (arr_get BC b) 0) as [Cz|Cz].
  - run btCh3 VBh1 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 4 (EVar 39))]
        (H1P ++ [(7, EVar 36); (28, EAdd (EAdd (EVar 32) (EShl (EAdd (EVar 39) (ELit 1)) 1)) (ELit 2976));
                 (29, EAdd (EAdd (EVar 32) (EShl (EAdd (EVar 39) (ELit 1)) 1)) (ELit 2976));
                 (15, EShl (EAdd (EVar 39) (ELit 2)) 32)])
        [S; T; sa; ML; ovf; MC; FBa; b] FC DL HP DP BC.
    all: try vclose.
    bt_blk_nomem Hms ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
    all: try hclose.
  - run btCh3 VBh1 20%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 39))]
        (H1P ++ [(7, EVar 36); (28, EAdd (EAdd (EVar 32) (EShl (EAdd (EVar 39) (ELit 1)) 1)) (ELit 2976));
                 (29, EAdd (EAdd (EVar 32) (EShl (EAdd (EVar 39) (ELit 1)) 1)) (ELit 2976));
                 (15, EShl (EAdd (EVar 39) (ELit 2)) 32)])
        [S; T; sa; ML; ovf; MC; FBa; b] FC DL HP DP BC.
    all: try vclose.
    bt_blk_nomem Hms ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
    all: try hclose. all: try (bt_nf; rewrite Vb; f_equal; lia).
Qed.

(* ---------------- the fix, part 1, +0x12f4 .. +0x1328: bl_count[b]--, bl_count[b + 1] += 2 ---------------- *)
Definition HF2 : Z := (addr! (AddrA.f_build_tree + 0x1328)).
Definition btCh4 : cfg := CFG FB [] [EVar 1%nat] [HF2] [].

Lemma p1_fix1A : forall regs m1 m BC ovf b,
  CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 <= b <= ML - 1 -> 0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  H1F regs MC FBa ovf b (arr_get BC b) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12f4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1328)) : word) m' s6a_rom)
    /\ CI m1 m' (W5 (arr_set (arr_set BC b (wrap16 (arr_get BC b - 1))) (b + 1) (wrap16 (arr_get BC (b + 1) + 2))))
    /\ H1M R MC FBa ovf
    /\ (forall r : reg, reg_in r [11; 15; 19; 28; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m BC ovf b HC HZ RBC LBC Hb Hovf Hmc HFBa HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P16 & P17 & P6 & P12 & P13 & P24 & P26 & P9 & P22 & P23 & P25 & P20 & P14 & P27) & P7 & P15
                     & P19 & P30 & P31).
  pose proof (RBC b ltac:(lia)) as Rb. pose proof (RBC (b + 1) ltac:(lia)) as Rb1.
  assert (Vb : pb BC b = arr_get BC b)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  assert (Vb1 : pb BC (b + 1) = arr_get BC (b + 1))
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  (* srai's 2 (b + 1), as the run computes it *)
  assert (HD1 : (b * 2 ^ 32 + 4294967296) / 2 ^ 31 = 2 * b + 2)
    by (replace (b * 2 ^ 32 + 4294967296) with ((2 * b + 2) * 2 ^ 31) by lia; apply Z.div_mul; lia).
  run btCh4 VBh1 20%nat [false; false] [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EAdd (EVar 39) (ELit 1)))]
      (H1P ++ [(7, EVar 36); (15, EShl (EAdd (EVar 39) (ELit 1)) 32); (19, EApp1 4 (EVar 39));
               (30, EAdd (EAdd (EVar 32) (EShl (EVar 39) 1)) (ELit 2976));
               (31, EAdd (EShr (EAdd (EAdd (EVar 32) (EShl (EVar 39) 1)) (ELit 2976)) 3) (ELit 2147450880))])
      [S; T; sa; ML; ovf; MC; FBa; b] FC DL HP DP BC.
  all: try vclose.
  nf_in Hms. rewrite ?Vb, ?Vb1 in Hms.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc b; KBlc (b + 1)] ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
  all: try (rewrite ?wrap16_sx_addkA; first [reflexivity | f_equal; f_equal; lia]).
  all: try hclose.
Qed.

(* ---------------- the fix, part 2, +0x1328: bl_count[max_length]--, overflow -= 2, the loop's test ---------------- *)
Definition HEX : Z := (addr! (AddrA.f_build_tree + 0x14e4)).
Definition btCh5 : cfg := CFG FB [] [EVar 1%nat] [HHD; HEX] [].

Lemma p1_fix2A : forall regs m1 m BC ovf,
  CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  H1M regs MC FBa ovf ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1328)) : word) m s6a_rom)
            (mkst R (if 2 <? ovf then ((waddr! (AddrA.f_build_tree + 0x12a4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x14e4)) : word)) m' s6a_rom)
    /\ CI m1 m' (W5 (arr_set BC ML (wrap16 (arr_get BC ML - 1))))
    /\ H1O R MC FBa (ovf - 2)
    /\ (forall r : reg, reg_in r [11; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m BC ovf HC HZ RBC LBC Hovf Hmc HFBa HR0.
  open_ci HC HZ.
  pose proof ml_rangeA as Hml.
  pose proof HR0 as ((P10 & P16 & P17 & P6 & P12 & P13 & P24 & P26 & P9 & P22 & P23 & P25 & P20 & P14 & P27) & P7).
  pose proof (RBC ML ltac:(lia)) as Rm.
  assert (Vm : pb BC ML = arr_get BC ML)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  destruct (Z.ltb_spec 2 ovf) as [Co|Co].
  - run btCh5 VBh1 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 4 (EVar 35))] (H1P ++ [(7, EVar 36)])
        [S; T; sa; ML; ovf; MC; FBa; 0] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vm in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc ML] ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
    all: try (rewrite ?wrap16_sx_addkA; first [reflexivity | f_equal; f_equal; lia]).
    all: try hclose.
  - run btCh5 VBh1 20%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 35))] (H1P ++ [(7, EVar 36)])
        [S; T; sa; ML; ovf; MC; FBa; 0] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vm in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc ML] ltac:(split; [hregs HR Hfr | bt_fr_weak Hfr]).
    all: try (rewrite ?wrap16_sx_addkA; first [reflexivity | f_equal; f_equal; lia]).
    all: try hclose.
Qed.

(* ---------------- the compositions (U's BuildTree6u_8 h1_scan / h1_trip / h1_loop) ---------------- *)
Lemma p1_scanA : forall f b regs m1 m BC ovf,
  Z.of_nat f = b + 1 -> CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 <= b <= ML - 1 -> 0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  0 <= gen_bitlen_find f (W5 BC) b ->
  H1S regs MC FBa ovf b ->
  let r := gen_bitlen_find f (W5 BC) b in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12b4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x12f4)) : word) m s6a_rom)
    /\ H1F R MC FBa ovf r (arr_get BC r) /\ 0 <= r <= b
    /\ (forall r : reg, reg_in r [11; 15; 19; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros b regs m1 m BC ovf Hf HC HZ RBC LBC Hb Hovf Hmc HFBa Hr HR0; [lia|].
  cbn [gen_bitlen_find] in Hr |- *. rewrite bt_bl_count_get in Hr |- *.
  pose proof ml_rangeA as Hml.
  destruct (p1_scan_stepA regs m1 m BC ovf b HC HZ RBC LBC Hb Hovf Hmc HFBa HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC b) 0) as [Cz|Cz].
  - assert (Hb1 : 1 <= b).
    { pose proof (GenBitlenModel.find_spec f _ (b - 1) Hr) as (A & _). cbv zeta in A. lia. }
    destruct (IH (b - 1) R1 m1 m BC ovf ltac:(lia) HC HZ RBC LBC ltac:(lia) Hovf Hmc HFBa Hr HR1)
      as (R2 & Hms2 & HR2 & Hr2 & Hfr2).
    exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HR2|]. split; [lia|].
    intros r Hq. rewrite (Hfr2 r Hq). exact (Hfr1 r Hq).
  - exists R1. split; [exact Hms1|]. split; [exact HR1|]. split; [lia | exact Hfr1].
Qed.

Definition CLOBH1 : list reg := [5; 6; 7; 10; 11; 12; 13; 15; 16; 17; 19; 28; 29; 30; 31]%bv.

Lemma p1_tripA : forall regs m1 m BC ovf,
  CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  0 <= gen_bitlen_find (Z.to_nat ML) (W5 BC) (ML - 1) ->
  H1O regs MC FBa ovf ->
  let r := gen_bitlen_find (Z.to_nat ML) (W5 BC) (ML - 1) in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12a4)) : word) m s6a_rom)
            (mkst R (if 2 <? ovf then ((waddr! (AddrA.f_build_tree + 0x12a4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x14e4)) : word)) m' s6a_rom)
    /\ CI m1 m' (W5 (GenBitlenModel.bl_adj ML BC r))
    /\ (forall i, 0 <= i < 16 -> 0 <= arr_get (GenBitlenModel.bl_adj ML BC r) i < 65536)
    /\ arr_len (GenBitlenModel.bl_adj ML BC r) = 16
    /\ H1O R MC FBa (ovf - 2)
    /\ (forall r : reg, reg_in r CLOBH1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m BC ovf HC HZ RBC LBC Hovf Hmc HFBa Hr HR0.
  pose proof ml_rangeA as Hml.
  destruct (p1_headA regs m ovf HR0 Hovf Hmc HFBa) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (p1_scanA (Z.to_nat ML) (ML - 1) R1 m1 m BC ovf ltac:(lia) HC HZ RBC LBC ltac:(lia) Hovf Hmc HFBa Hr HR1)
    as (R2 & Hms2 & HR2 & Hr2 & Hfr2).
  cbv zeta. set (r := gen_bitlen_find (Z.to_nat ML) (W5 BC) (ML - 1)) in *.
  destruct (p1_fix1A R2 m1 m BC ovf r HC HZ RBC LBC ltac:(lia) Hovf Hmc HFBa HR2) as (R3 & m3 & Hms3 & HC3 & HR3 & Hfr3).
  set (BC1 := arr_set (arr_set BC r (wrap16 (arr_get BC r - 1))) (r + 1) (wrap16 (arr_get BC (r + 1) + 2))) in *.
  assert (RBC1 : forall i, 0 <= i < 16 -> 0 <= arr_get BC1 i < 65536)
    by (subst BC1; apply blc_set_rangeA; apply blc_set_rangeA; exact RBC).
  assert (LBC1 : arr_len BC1 = 16) by (subst BC1; rewrite !arr_len_set; exact LBC).
  destruct (p1_fix2A R3 m1 m3 BC1 ovf HC3 HZ RBC1 LBC1 Hovf Hmc HFBa HR3) as (R4 & m4 & Hms4 & HC4 & HR4 & Hfr4).
  assert (EB : GenBitlenModel.bl_adj ML BC r = arr_set BC1 ML (wrap16 (arr_get BC1 ML - 1))).
  { unfold GenBitlenModel.bl_adj, BC1. rewrite (arr_get_set BC r (r + 1)).
    replace ((r =? r + 1) && arr_inb BC r) with false
      by (symmetry; rewrite Bool.andb_false_iff; left; apply Z.eqb_neq; lia).
    reflexivity. }
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  rewrite EB. split; [exact HC4|].
  split; [apply blc_set_rangeA; exact RBC1|]. split; [rewrite arr_len_set; exact LBC1|]. split; [exact HR4|].
  intros q Hq.
  rewrite (Hfr4 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  rewrite (Hfr3 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  rewrite (Hfr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  apply Hfr1. eapply reg_in_sub; [| exact Hq]; reflexivity.
Qed.

Lemma p1_loopA : forall f regs m1 m BC ovf,
  ovf <= 2 * Z.of_nat f ->
  CI m1 m (W5 BC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  0 < ovf < 600 -> 0 <= MC < 600 -> 0 <= FBa < 2 ^ 63 ->
  GenBitlenModel.gb2_ok ML f (W5 BC) ovf ->
  H1O regs MC FBa ovf ->
  exists R m' BC' ovf',
    gen_bitlen_loop2 f (W5 BC) ML ovf = W5 BC'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x12a4)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_build_tree + 0x14e4)) : word) m' s6a_rom)
    /\ CI m1 m' (W5 BC')
    /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ arr_len BC' = 16
    /\ H1O R MC FBa ovf'
    /\ (forall r : reg, reg_in r CLOBH1 = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros regs m1 m BC ovf Hf HC HZ RBC LBC Hovf Hmc HFBa HOK HR0; [lia|].
  pose proof (GenBitlenModel.gb2_ok_step t ML f ds FC DL HP HL HM DP BC OL SL MC ovf HOK) as [Hr Hrest].
  rewrite (GenBitlenModel.GL2_step t ML f ds FC DL HP HL HM DP BC OL SL MC ovf). cbv zeta.
  destruct (p1_tripA regs m1 m BC ovf HC HZ RBC LBC Hovf Hmc HFBa Hr HR0)
    as (R1 & m2 & Hms1 & HC1 & RBC1 & LBC1 & HR1 & Hfr1).
  destruct (Z.ltb_spec 2 ovf) as [C|C].
  - replace (0 <? ovf - 2) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH R1 m1 m2 _ (ovf - 2) ltac:(lia) HC1 HZ RBC1 LBC1 ltac:(lia) Hmc HFBa (Hrest ltac:(lia)) HR1)
      as (R2 & m3 & BC' & ovf' & E2 & Hms2 & HC2 & RBC2 & LBC2 & HR2 & Hfr2).
    exists R2, m3, BC', ovf'. split; [exact E2|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact RBC2|]. split; [exact LBC2|]. split; [exact HR2|].
    intros r Hr'. rewrite (Hfr2 r Hr'). exact (Hfr1 r Hr').
  - replace (0 <? ovf - 2) with false by (symmetry; apply Z.ltb_ge; lia).
    eexists R1, m2, _, (ovf - 2). split; [reflexivity|]. split; [exact Hms1|].
    split; [exact HC1|]. split; [exact RBC1|]. split; [exact LBC1|]. split; [exact HR1 | exact Hfr1].
Qed.

End H1.
End Walk.
End FXG.
