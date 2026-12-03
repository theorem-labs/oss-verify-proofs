(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 bd0aea10536be9bda156abcefd338b66 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 14: gen_bitlen's first loop, the body's
   second half (opt_len, and static_len when there is a static tree; U's BuildTree6u_7b / 7c), and the latch
   (overflow, h++, the exit tests). NEW. *)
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


(* ---------------- the body's second half, +0x115c .. the latch (+0x1084): opt_len, static_len ---------------- *)
Definition GLT : Z := (addr! (AddrA.f_build_tree + 0x1084)).
Definition btCb2 : cfg := CFG FB [] [EVar 1%nat] [GLT] [].
(* EVar 32 S, 33 T, 34 sa, 35 n, 36 bits, 37 xbits, 38 opt_len, 39 static_len, 40 the static tree *)
Definition VBb2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 600); (36%nat, 16); (37%nat, 16); (38%nat, 2 ^ 64);
   (39%nat, 2 ^ 64); (40%nat, 2 ^ 32)].
Definition GBP2 : list (Z * expr) :=
  [(7, EShl (EVar 35) 2); (11, EAdd (EVar 33) (EShl (EVar 35) 2)); (28, EVar 36); (12, EVar 37);
   (20, EAdd (EVar 32) (ELit 5912)); (21, EVar 40); (9, EVar 34); (26, ELit 2147450880)].
Definition CLOBY : list reg := [7; 11; 12; 28; 29]%bv.

Local Ltac ceqA :=
  bt_nf; bt_vfix;
  repeat match goal with H : _ mod 2 ^ 32 = GenBitlenModel.xbits _ _ |- context [_ mod 2 ^ 32] => rewrite H end;
  repeat match goal with H : GenBitlenModel.xbits _ ?n = 0 |- context [GenBitlenModel.xbits _ ?n] => rewrite H end;
  rewrite <- ?(BuildTree6u_2.stree_Len_dl t);
  first [ reflexivity | f_equal; lia | f_equal; ring ].

Lemma gB2 : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc h ovf ld n bits,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa mc ->
  0 <= n < E -> n < tsize t -> 1 <= bits <= ML -> 0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) -> arr_len FC = tsize t ->
  (STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t)) -> rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  GLX regs MC FBa h ovf ld n bits ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x115c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1084)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP HL HM DP BC (wrap64 (OL + arr_get FC n * (bits + xbits n)))
                   (if stree_has t then wrap64 (SL + arr_get FC n * (stree_Len t n + xbits n)) else SL) MC)
    /\ GLL R MC FBa h ovf ld
    /\ (forall r : reg, reg_in r CLOBY = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc h ovf ld n bits HC HZ HLG Hn Hnt Hbits HOL HSL RFC LFC
         HSTS HRT HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOCG_keep3 m1 m Fv FBa mc HAG0 HLG)
    as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  open_ci HC HZ.
  pose proof (bta_rI _ _ _ _ _ _ _ _ _ _ _ HH) as HRI.
  pose proof HR0 as ((((P23 & P25 & P21 & P19 & P22 & P1 & P24 & P9 & P26 & P27 & P20 & P14) & P5 & P10 & P17 & P16 & P6
                      & P15) & P13) & P7 & P11 & P28 & P12).
  pose proof ml_rangeA as Hml. pose proof base_rangeA as Hbase.
  pose proof (xbits_rangeA n) as Rx.
  assert (Vf : pb FC n = arr_get FC n)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  pose proof (RFC n ltac:(lia)) as Rf.
  (* the state misses the tables' window *)
  pose proof (mapped_rodA_apart s6a_segs _ S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RODS & _).
  cbn [tr_lo tr_hi R6a] in RODS.
  assert (AP_ST : apz S 5968 AddrA.d__dist_code 3392) by (unfold apz; lia).
  clear RODS.
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (clear - t; destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs].
  - replace (stree_has t) with false by (symmetry; apply not_true_iff_false; intros Hs;
                                        apply (proj1 (BtA_2.stree_has_STPA t)) in Hs; exact (Hs Cs)).
    run btCb2 VBb2 40%nat [false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EVar 38)]
        GBP2 [S; T; sa; n; bits; xbits n; OL; SL; STP R6a t] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vf in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KOptW] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
    all: try ceqA.
  - replace (stree_has t) with true by (symmetry; apply (proj2 (BtA_2.stree_has_STPA t)); exact Cs).
    specialize (HSTS Cs).
    pose proof (BtA_2.stree_cellsA t m HRC Cs) as Cstl.
    pose proof (BtA_2.STP_rodA t Cs) as (Hstr1 & Hstr2 & Hstr4).
    assert (Hsl : E <= BtA_2.slenA t)
      by (clear - t Cs; unfold BtA_2.slenA; destruct t; cbn in *;
          unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia).
    pose proof (BtA_2.stree_dl_boundA t n ltac:(lia)) as Rs.
    assert (Vs : pb (BuildTree6u_1.stree_dl t) n = arr_get (BuildTree6u_1.stree_dl t) n)
      by (unfold pb; apply Z.mod_small; lia).
    assert (HAT : amem_rng (STP R6a t) (4 * BtA_2.slenA t)) by (unfold amem_rng, SHB; lia).
    run btCb2 VBb2 60%nat [false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EVar 38); RVal (ELit 0);
         RVal (EAdd (EVar 32) (ELit 5920)); RVal (ELit 0); RVal (EApp1 6 (EVar 35)); RVal (EVar 39)]
        GBP2 [S; T; sa; n; bits; xbits n; OL; SL; STP R6a t] FC DL HP DP BC.
    all: try vclose.
    nf_in Hms. rewrite ?Vf, ?Vs in Hms.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KOptW; KStatW] ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
    all: try ceqA.
Qed.

(* ---------------- the latch, +0x1084: overflow, h++, the exit tests ---------------- *)
Definition GX0 : Z := (addr! (AddrA.f_build_tree + 0x1624)).
Definition GOV : Z := (addr! (AddrA.f_build_tree + 0x1268)).
Definition GHD : Z := (addr! (AddrA.f_build_tree + 0x10a4)).
Definition btCl : cfg := CFG FB [] [EVar 1%nat] [GHD; GX0; GOV] [].
(* EVar 32 S, 33 h, 34 overflow, 35 the parent's Len, 36 max_length *)
Definition VBl : bounds := [(32%nat, 2 ^ 63); (33%nat, 600); (34%nat, 600); (35%nat, 65536); (36%nat, 16)].
Definition GLP : list (Z * expr) :=
  [(13, EVar 35); (22, EVar 36); (15, EVar 34); (17, EAdd (EVar 33) (ELit 1)); (16, ELit 4294967295); (6, ELit 573);
   (10, EAdd (EAdd (EVar 32) (ELit 3008)) (EShl (EVar 33) 2)); (5, EAdd (EAdd (EVar 32) (ELit 3008)) (EShl (EVar 33) 2))].
Definition CLOBL : list reg := [5; 10; 11; 15; 17]%bv.

(* the latch's side goals and register values: (h + 1) land 0xffffffff, the overflow flag *)
Local Ltac lclose :=
  lazymatch goal with
  | H : mstepsF _ _ _ _ |- _ => fail
  | |- _ => change 4294967295 with (Z.ones 32) in *; rewrite ?Z.land_ones by lia; rewrite ?Z.mod_small by lia;
            ltb_tf; zlit_logic; rewrite ?(szwrap_small 32) by lia; lia
  end.

Lemma gL : forall regs m MC FBa h ovf ld,
  1 <= h <= 572 -> 0 <= ovf < 573 -> 0 <= ld < 65536 -> GLL regs MC FBa h ovf ld ->
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1084)) : word) m s6a_rom)
            (mkst R (if h =? 572 then (if ovf' =? 0 then ((waddr! (AddrA.f_build_tree + 0x1624)) : word)
                                       else ((waddr! (AddrA.f_build_tree + 0x1268)) : word))
                     else ((waddr! (AddrA.f_build_tree + 0x10a4)) : word)) m s6a_rom)
    /\ GLR R MC FBa (h + 1) ovf'
    /\ (forall r : reg, reg_in r CLOBL = false -> getr R r = getr regs r).
Proof.
  intros regs m MC FBa h ovf ld Hh Hovf Hld HR0. cbv zeta.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'.
  pose proof HR0 as (((P23 & P25 & P21 & P19 & P22 & P1 & P24 & P9 & P26 & P27 & P20 & P14) & P5 & P10 & P17 & P16 & P6
                      & P15) & P13).
  pose proof ml_rangeA as Hml.
  set (A0 := arr_make 1 0).
  destruct (Z.ltb_spec ld ML) as [Cb|Cb].
  - replace (ML <=? ld) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (Z.eqb_spec h 572) as [Ch|Ch].
    + destruct (Z.eqb_spec ovf 0) as [Co|Co].
      * run btCl VBl 20%nat [true; true] (@nil (option expr)) GLP [S; h; ovf; ld; ML] A0 A0 A0 A0 A0.
        all: try lclose.
        bt_blk_nomem Hms ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
        all: try (f_equal; lclose).
      * run btCl VBl 20%nat [true; false] (@nil (option expr)) GLP [S; h; ovf; ld; ML] A0 A0 A0 A0 A0.
        all: try lclose.
        bt_blk_nomem Hms ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
        all: try (f_equal; lclose).
    + run btCl VBl 20%nat [false] (@nil (option expr)) GLP [S; h; ovf; ld; ML] A0 A0 A0 A0 A0.
        all: try lclose.
      bt_blk_nomem Hms ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
      all: try (f_equal; lclose).
  - replace (ML <=? ld) with true by (symmetry; apply Z.leb_le; lia).
    replace (ovf + 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (Z.eqb_spec h 572) as [Ch|Ch].
    + run btCl VBl 20%nat [true; false] (@nil (option expr)) GLP [S; h; ovf; ld; ML] A0 A0 A0 A0 A0.
        all: try lclose.
      bt_blk_nomem Hms ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
      all: try (f_equal; lclose).
    + run btCl VBl 20%nat [false] (@nil (option expr)) GLP [S; h; ovf; ld; ML] A0 A0 A0 A0 A0.
        all: try lclose.
      bt_blk_nomem Hms ltac:(split; [gregs HR Hfr | bt_fr_weak Hfr]).
      all: try (f_equal; lclose).
Qed.

End Walk.
End FXG.
