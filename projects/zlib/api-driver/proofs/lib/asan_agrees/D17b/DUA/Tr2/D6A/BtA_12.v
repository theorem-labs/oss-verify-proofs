(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 fd44902fcc93ed86994878e5d4c42b6a *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 12: gen_bitlen after its memset
   (+0xff4): tree[heap[heap_max]].Len = 0 and the first loop's set-up, then the loop's three blocks (U's
   BuildTree6u_7 / 7b / 7c in the ASan order): the head (n = heap[h], bits from the parent's Len, tree[n].Len = bits),
   the body for n <= max_code (bl_count[bits]++, opt_len, static_len), the latch (overflow, h++, the exit tests).
   NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10.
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

Lemma LOCG_keep2 : forall m1 m Fv FBa mc, agree_out GB m1 m -> LOCG m1 Fv FBa mc -> LOCG m Fv FBa mc.
Proof. exact (BtA_10.LOCG_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.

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
(* the extra bits table: in the image, 8-aligned, one 4-byte entry per code from BASE to elems *)
Lemma EXP_rangeA : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= AddrA.d_extra_blbits + 0x4c /\ EXP R6a t mod 8 = 0.
Proof.
  clear - t. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES;
    repeat split; try lia; reflexivity.
Qed.

(* extra_bits[i]'s 4 bytes (U's BuildTree6u_7 extra_read, on the ASan tables) *)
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

(* a shadow byte read whose value k is known from a cell (a partial granule's: 0, or above the access's offset) *)
Lemma shrd_k : forall m a x k, cell s6a_segs m (shadow_of x) 1 k -> 0 <= k < 8 -> a = x / 2 ^ 3 + 2147450880 ->
  exists bs, rdn s6a_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros m a x k Hc Hk ->. rewrite <- shadow_of_div. exists (Z_to_le_bytes 1 k). split; [exact Hc|].
  rewrite bytes_le_to_Z_of_Z. apply Z.mod_small. cbn. lia.
Qed.

Lemma stree_pbA : forall n, 0 <= n < BtA_2.slenA t -> pb (BuildTree6u_1.stree_dl t) n = arr_get (BuildTree6u_1.stree_dl t) n.
Proof. intros n Hn. unfold pb. apply Z.mod_small. pose proof (BtA_2.stree_dl_boundA t n Hn). lia. Qed.

(* bl_count[i] (the read hook knows the trees' 4-byte strides only) *)
Lemma bc_readA : forall m BC i a, cells s6a_segs m (S + 2976) 2 2 16 (arr_get BC) -> 0 <= i < 16 ->
  0 <= arr_get BC i < 65536 -> a = S + i * 2 ^ 1 + 2976 ->
  exists bs, rdn s6a_segs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb BC i.
Proof.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  replace (S + i * 2 ^ 1 + 2976) with (S + 2976 + 2 * i) by lia.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.

(* gen_bitlen's registers outside the first loop's own: the tree, max_code, the static tree, extra_base, max_length,
   extra bits, &bl_count, sa, the shadow base, the frame, &opt_len, 2976 *)
Definition GBASE (R : bvmap 5 word) (MC FBa : Z) : Prop :=
  getr R 23 = zw T /\ getr R 25 = zw MC /\ getr R 21 = zw (STP R6a t) /\ getr R 19 = zw BASE
  /\ getr R 22 = zw ML /\ getr R 1 = zw (EXP R6a t) /\ getr R 24 = zw (S + 2976) /\ getr R 9 = zw sa
  /\ getr R 26 = zw 2147450880 /\ getr R 27 = zw FBa /\ getr R 20 = zw (S + 5912) /\ getr R 14 = zw 2976.
(* the first loop's head, +0x10a4: &heap[h] (twice), h + 1, the 32-bit mask, 573, overflow *)
Definition GLR (R : bvmap 5 word) (MC FBa h ovf : Z) : Prop :=
  GBASE R MC FBa /\ getr R 5 = zw (S + 3008 + 4 * h) /\ getr R 10 = zw (S + 3008 + 4 * h)
  /\ getr R 17 = zw (h + 1) /\ getr R 16 = zw 4294967295 /\ getr R 6 = zw 573 /\ getr R 15 = zw ovf.
(* the latch, +0x1084: GLR and the parent's Len *)
Definition GLL (R : bvmap 5 word) (MC FBa h ovf ld : Z) : Prop := GLR R MC FBa h ovf /\ getr R 13 = zw ld.
(* the body, +0x110c: GLL and n, 4 n, &tree[n], bits *)
Definition GLB (R : bvmap 5 word) (MC FBa h ovf ld n bits : Z) : Prop :=
  GLL R MC FBa h ovf ld /\ getr R 29 = zw n /\ getr R 7 = zw (4 * n) /\ getr R 11 = zw (T + 4 * n)
  /\ getr R 28 = zw bits.
(* the body's second half, +0x115c: GLB but n, and xbits *)
Definition GLX (R : bvmap 5 word) (MC FBa h ovf ld n bits : Z) : Prop :=
  GLL R MC FBa h ovf ld /\ getr R 7 = zw (4 * n) /\ getr R 11 = zw (T + 4 * n) /\ getr R 28 = zw bits
  /\ getr R 12 = zw (xbits n).

Local Ltac gregs HR Hfr := unfold GLX, GLB, GLL, GLR, GBASE; bt_regs_of HR Hfr.

(* the run's view terms (stF) unfolded in the run fact itself, so the store kinds and the state meet them *)
Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.

(* the side goals over a view of the state (stF): separations, a shadow address's bounds, footprint accesses *)
Local Ltac vclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf; bt_vfix; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
            first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0
                  | eapply bc_readA; [eassumption | lia | lia | lia] ]
  end.

(* ---------------- +0xff4 .. the first loop's head (+0x10a4): tree[heap[heap_max]].Len = 0, the set-up ---------------- *)
Definition GH : Z := (addr! (AddrA.f_build_tree + 0x10a4)).
Definition btCh : cfg := CFG FB [] [EVar 1%nat] [GH] [].
(* EVar 32 S, 33 T, 34 heap_max, 35 sa, 36 the frame, 37 extra bits *)
Definition VBh : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 32)].
Definition CLOBH : list reg := [1; 5; 6; 10; 11; 12; 14; 15; 16; 17; 24; 27]%bv.

Lemma hA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa mc ->
  arr_len HP = 573 -> 1 <= HM <= 571 -> 0 <= arr_get HP HM < tsize t -> 0 <= FBa < 2 ^ 63 ->
  getr regs 23 = zw T -> getr regs 25 = zw MC -> getr regs 21 = zw (STP R6a t) -> getr regs 19 = zw BASE
  -> getr regs 22 = zw ML -> getr regs 9 = zw sa -> getr regs 26 = zw 2147450880 -> getr regs 24 = zw (S + 5304)
  -> getr regs 27 = zw (S + 3008) -> getr regs 20 = zw (S + 5912) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xff4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x10a4)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP BC OL SL MC)
    /\ GLR R MC FBa (HM + 1) 0
    /\ (forall r : reg, reg_in r CLOBH = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HLG HLh Hhm Hn HFBa
         P23 P25 P21 P19 P22 P9 P26 P24 P27 P20.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOCG_keep2 m1 m Fv FBa mc HAG0 HLG)
    as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  open_ci HC HZ.
  assert (VH : hv HP HM = arr_get HP HM) by (apply hv_get; lia).
  assert (HEXP : 0 <= EXP R6a t < 2 ^ 32) by (clear - t; destruct t; cbn; lia).
  run btCh VBh 40%nat [false; false; false]
      [RVal (EVar 34); RVal (ELit 0); RVal (EApp1 2 (EVar 34)); RVal (ELit 0); RVal (EVar 36);
       RVal (EAdd (EVar 32) (ELit 2976)); RVal (EVar 37); RVal (EVar 32)]
      [(24, EAdd (EVar 32) (ELit 5304)); (27, EAdd (EVar 32) (ELit 3008)); (26, ELit 2147450880); (23, EVar 33);
       (9, EVar 35)]
      [S; T; HM; sa; FBa; EXP R6a t] FC DL HP DP BC.
  all: try vclose.
  nf_in Hms. rewrite ?VH in Hms.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP HM)]
    ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
  all: try (cbn [BuildTree6u_1.stF]; rewrite ?VH; reflexivity).
Qed.

(* ---------------- the head, +0x10a4: n = heap[h], bits from the parent's Len, tree[n].Len = bits ---------------- *)
Definition GL : Z := (addr! (AddrA.f_build_tree + 0x1084)).
Definition GBd : Z := (addr! (AddrA.f_build_tree + 0x110c)).
Definition btCa : cfg := CFG FB [] [EVar 1%nat] [GL; GBd] [].
(* EVar 32 S, 33 T, 34 h, 35 sa, 36 max_code, 37 max_length *)
Definition VBa : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 2 ^ 63); (36%nat, 600); (37%nat, 16)].
Definition GAP : list (Z * expr) :=
  [(5, EAdd (EAdd (EVar 32) (ELit 3008)) (EShl (EVar 34) 2)); (10, EAdd (EAdd (EVar 32) (ELit 3008)) (EShl (EVar 34) 2));
   (23, EVar 33); (22, EVar 37); (25, EVar 36); (26, ELit 2147450880)].
Definition GAR : list (option expr) :=
  [RVal (ELit 0); RVal (EApp1 2 (EVar 34)); RVal (ELit 0); RVal (EApp1 1 (EApp1 2 (EVar 34))); RVal (ELit 0);
   RVal (EApp1 1 (EApp1 1 (EApp1 2 (EVar 34))))].
Definition CLOBA : list reg := [7; 11; 12; 13; 28; 29]%bv.

Lemma gA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC FBa h ovf,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  arr_len HP = 573 -> 1 <= h <= 572 -> 0 <= MC < 600 ->
  0 <= arr_get HP h < tsize t -> 0 <= arr_get DL (arr_get HP h) < tsize t ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) -> arr_len DL = tsize t ->
  GLR regs MC FBa h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x10a4)) : word) m s6a_rom)
            (mkst R (if MC <? n then ((waddr! (AddrA.f_build_tree + 0x1084)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x110c)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC (arr_set DL n (wrap16 bits)) HP HL HM DP BC OL SL MC)
    /\ (if MC <? n then GLL R MC FBa h ovf ld else GLB R MC FBa h ovf ld n bits)
    /\ (forall r : reg, reg_in r CLOBA = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC FBa h ovf HC HZ HLh Hh Hmc Rn Rd RDL LDL HR0. cbv zeta.
  open_ci HC HZ.
  pose proof HR0 as ((P23 & P25 & P21 & P19 & P22 & P1 & P24 & P9 & P26 & P27 & P20 & P14) & P5 & P10 & P17 & P16 & P6 & P15).
  pose proof ml_rangeA as Hml.
  assert (Vh : hv HP h = arr_get HP h) by (apply hv_get; lia).
  assert (Vn : pb DL (arr_get HP h) = arr_get DL (arr_get HP h))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  assert (Vd : pb DL (arr_get DL (arr_get HP h)) = arr_get DL (arr_get DL (arr_get HP h)))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  pose proof (RDL (arr_get DL (arr_get HP h)) Rd) as Vdd.
  (* the parent's index as the read hook meets it *)
  assert (Vn' : pb DL (hv HP h) = arr_get DL (arr_get HP h)) by (rewrite Vh; exact Vn).
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl].
  - run btCa VBa 40%nat [false; false; false; true; true] GAR GAP [S; T; h; sa; MC; ML] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
  - run btCa VBa 40%nat [false; false; false; true; false] GAR GAP [S; T; h; sa; MC; ML] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
  - run btCa VBa 40%nat [false; false; false; false; true] GAR GAP [S; T; h; sa; MC; ML] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
  - run btCa VBa 40%nat [false; false; false; false; false] GAR GAP [S; T; h; sa; MC; ML] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vh, ?Vn, ?Vd in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
Qed.

End Walk.
End FXG.
