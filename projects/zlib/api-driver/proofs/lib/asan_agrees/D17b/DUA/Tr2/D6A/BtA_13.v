(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 f65aa31aee44eac1c0221c959423f606 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 13: gen_bitlen's first loop, the body
   for n <= max_code (U's BuildTree6u_7b / 7c): bl_count[bits]++ and xbits (the extra bits entry's shadow byte may be
   a partial granule's), then opt_len and static_len; and the latch (overflow, h++, the exit tests). NEW. *)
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
(* r2: the trees tables' shadow range is stated with shadow_of (           's BtA_2 form), which lia cannot read:
   BtTac6a.bt_acc_hook word for word, with the closed shadow_of terms computed before each bound's lia *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac bt_acc_hook_sh :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; bt_div_lia0] end
      | _ => match goal with H : rng RNG _ _ |- _ =>
               eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia] end
      end
  end.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_sh.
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

(* ---------------- the body's first half, +0x110c .. +0x115c: bl_count[bits]++, xbits ---------------- *)
Definition GX1 : Z := (addr! (AddrA.f_build_tree + 0x115c)).
Definition btCb1 : cfg := CFG FB [] [EVar 1%nat] [GX1] [].
(* EVar 32 S, 33 T, 34 sa, 35 n, 36 bits, 37 extra_base, 38 extra bits, 39 the extra entry's shadow byte *)
Definition VBb1 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 600); (36%nat, 16); (37%nat, 300); (38%nat, 2 ^ 32);
   (39%nat, 8)].
Definition GBP1 : list (Z * expr) :=
  [(24, EAdd (EVar 32) (ELit 2976)); (28, EVar 36); (29, EVar 35); (19, EVar 37); (1, EVar 38); (9, EVar 34);
   (26, ELit 2147450880)].
Definition CLOBX : list reg := [12; 29; 30]%bv.

Lemma gB1 : forall regs m1 m FC DL HP HL HM DP BC OL SL MC FBa h ovf ld n bits,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  0 <= n < E -> 1 <= bits <= ML ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  shz s6a_segs m (EXP R6a t) (4 * (E - BASE)) -> rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  GLB regs MC FBa h ovf ld n bits ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x110c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x115c)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP HL HM DP (arr_set BC bits (wrap16 (arr_get BC bits + 1))) OL SL MC)
    /\ GLX R MC FBa h ovf ld n bits
    /\ (forall r : reg, reg_in r CLOBX = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC FBa h ovf ld n bits HC HZ Hn Hbits RBC LBC HXS HRT HR0.
  open_ci HC HZ.
  pose proof (bta_rI _ _ _ _ _ _ _ _ _ _ _ HH) as HRI.
  pose proof HR0 as ((((P23 & P25 & P21 & P19 & P22 & P1 & P24 & P9 & P26 & P27 & P20 & P14) & P5 & P10 & P17 & P16 & P6
                      & P15) & P13) & P29 & P7 & P11 & P28).
  pose proof ml_rangeA as Hml. pose proof base_rangeA as Hbase. pose proof EXP_rangeA as (Hx1 & Hx2 & Hx8).
  pose proof (xbits_rangeA n) as Rx.
  assert (Vb : pb BC bits = arr_get BC bits)
    by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  assert (HAX : amem_rng (EXP R6a t) (4 * (E - BASE))) by (unfold amem_rng, SHB; lia).
  assert (HEXP : 0 <= EXP R6a t < 2 ^ 32) by lia.
  (* the state misses the tables' window *)
  pose proof (mapped_rodA_apart s6a_segs _ S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RODS & _).
  cbn [tr_lo tr_hi R6a] in RODS.
  assert (AP_ST : apz S 5968 AddrA.d__dist_code 3392) by (unfold apz; lia).
  clear RODS.
  destruct (Z.leb_spec BASE n) as [Cx|Cx].
  - assert (Vx : arr_get (sd_extra_bits t) (n - BASE) mod 2 ^ 32 = xbits n)
      by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_le _ _) Cx); apply Z.mod_small;
          unfold GenBitlenModel.xbits in Rx; rewrite (proj2 (Z.leb_le _ _) Cx) in Rx; lia).
    (* the entry's shadow byte: 0, or (the table's last, partial granule) above the entry's last byte's offset *)
    destruct (shz_cell s6a_segs m (EXP R6a t) (4 * (E - BASE)) (EXP R6a t + 4 * (n - BASE) + 3) ltac:(lia) ltac:(lia)
                ltac:(lia) HXS ltac:(lia)) as (k & Ck & Ak & Bk).
    assert (XR : forall a, a = (EXP R6a t + 4 * (n - BASE) + 3) / 2 ^ 3 + 2147450880 ->
              exists bs, rdn s6a_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = k)
      by (intros a Ea; exact (shrd_k m a _ k Ck Bk Ea)).
    unfold addr_ok in Ak.
    destruct (Z.eq_dec k 0) as [K0|K0].
    + subst k.
      run btCb1 VBb1 40%nat [false; true; false]
          [RVal (ELit 0); RVal (EApp1 4 (EVar 36)); RVal (ELit 0); RVal (EApp1 5 (ESub (EVar 35) (EVar 37)))]
          GBP1 [S; T; sa; n; bits; BASE; EXP R6a t; 0] FC DL HP DP BC.
      all: try (bt_nf; rewrite ?(szwrap_small 32) by lia; eapply extra_readA; [exact HRC | lia | lia]).
      all: try (apply XR; bt_nf; rewrite ?(szwrap_small 32) by lia; f_equal; bt_div_lia0).
      all: try vclose.
      nf_in Hms. rewrite ?Vb in Hms.
      bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc bits] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
      all: try (rewrite wrap16_sx_addkA; reflexivity).
    + run btCb1 VBb1 40%nat [false; true; true; true]
          [RVal (ELit 0); RVal (EApp1 4 (EVar 36)); RVal (EVar 39); RVal (EApp1 5 (ESub (EVar 35) (EVar 37)))]
          GBP1 [S; T; sa; n; bits; BASE; EXP R6a t; k] FC DL HP DP BC.
      all: try (bt_nf; rewrite ?(szwrap_small 32) by lia; eapply extra_readA; [exact HRC | lia | lia]).
      all: try (apply XR; bt_nf; rewrite ?(szwrap_small 32) by lia; f_equal; bt_div_lia0).
      all: try vclose.
      nf_in Hms. rewrite ?Vb in Hms.
      bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc bits] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
      all: try (rewrite wrap16_sx_addkA; reflexivity).
  - assert (Vx : xbits n = 0) by (unfold GenBitlenModel.xbits; rewrite (proj2 (Z.leb_gt _ _)) by lia; reflexivity).
    run btCb1 VBb1 40%nat [false; false] [RVal (ELit 0); RVal (EApp1 4 (EVar 36))]
        GBP1 [S; T; sa; n; bits; BASE; EXP R6a t; 0] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vb in Hms.
      bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KBlc bits] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
    all: try (rewrite wrap16_sx_addkA; reflexivity).
Qed.

End Walk.
End FXG.
