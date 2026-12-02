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
  intros regs m1 m a nc n v HG HZ HW Hn Hv. pose proof HG as (HC & La & HNS & (MFB & MFS) & (HNC & Lnc & Rnc)).
  open_gi HC HZ. open_fb.
  pose proof HW as (((P7 & P6 & P13 & P14 & P18 & P26 & P9 & P27) & P12 & P10) & P17).
  destruct (Z.eqb_spec n mc) as [C2|C2].
  - run btCw VBw 20%nat [true; true] [RVal (ELit 0)] WP9 [S; T; sa; FBa; mc; n; 0; 0; v] a DL HP DP BC.
    all: try vclose.
    gfin Hms HB HRC HAG MS MP MF MFB MFS HFf HFB HFBs [KFc n].
    + split; [rewrite arr_len_set; exact La|].
      split; [unfold BtA_18.NSH in *; destruct HNS as (N4 & N5 & N6 & N7); repeat split; cell_c|].
      split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
      split; [| split; [exact Lnc | exact Rnc]].
      apply NCX_otherA; [exact HNC | lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      rewrite length_Z_to_le_bytes. cbn. unfold apz in Ap1. lia.
    + split; [wregs HR Hfr | bt_fr_weak Hfr].
  - run btCw VBw 20%nat [true; false] [RVal (ELit 0)] WP9 [S; T; sa; FBa; mc; n; 0; 0; v] a DL HP DP BC.
    all: try vclose.
    gfin Hms HB HRC HAG MS MP MF MFB MFS HFf HFB HFBs [KFc n].
    + split; [rewrite arr_len_set; exact La|].
      split; [unfold BtA_18.NSH in *; destruct HNS as (N4 & N5 & N6 & N7); repeat split; cell_c|].
      split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
      split; [| split; [exact Lnc | exact Rnc]].
      apply NCX_otherA; [exact HNC | lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      rewrite length_Z_to_le_bytes. cbn. unfold apz in Ap1. lia.
    + split; [wregs HR Hfr | bt_fr_weak Hfr].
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
