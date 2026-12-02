(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 8b3473cd90a3490807e25b780897e8ec *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 20: the epilogue (+0x1928 .. ret):
   next_code's shadow poisoned again (f8), the frame's magic retired (0x45e0360e); on the fake frame its shadow f5 and
   its slot flag cleared, on the real frame its shadow cleared; the saved registers restored and the return. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_19.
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
Lemma EXP_rangeA : AddrA.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= (addr! (AddrA.d_extra_blbits + 0x4c)) /\ EXP R6a t mod 8 = 0.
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
Local Abbreviation FBM := BtA_18.FBM.

(* the registers build_tree saved at its entry, in [sp - 104, sp) *)
Definition SAV (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (sp - 8) 8 (bv_unsigned (getr regs0 1)) /\ cell s6a_segs m (sp - 16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6a_segs m (sp - 24) 8 (bv_unsigned (getr regs0 9)) /\ cell s6a_segs m (sp - 32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6a_segs m (sp - 40) 8 (bv_unsigned (getr regs0 19)) /\ cell s6a_segs m (sp - 48) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6a_segs m (sp - 56) 8 (bv_unsigned (getr regs0 21)) /\ cell s6a_segs m (sp - 64) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6a_segs m (sp - 72) 8 (bv_unsigned (getr regs0 23)) /\ cell s6a_segs m (sp - 80) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6a_segs m (sp - 88) 8 (bv_unsigned (getr regs0 25)) /\ cell s6a_segs m (sp - 96) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6a_segs m (sp - 104) 8 (bv_unsigned (getr regs0 27)).

(* after the restore: sp and the callee-saved registers as at the entry *)
Definition RESTORED (R regs0 : bvmap 5 word) : Prop :=
  getr R 2 = zw sp /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
  /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22
  /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26
  /\ getr R 27 = getr regs0 27.

(* EVar 32 S, 33 T, 34 sa, 35 the frame, 36 sp, 37 the fake frame or 0, 38 .. 50 the saved registers, 51 the slot
   flag's address *)
Definition VBe : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64);
   (50%nat, 2 ^ 64); (51%nat, 2 ^ 63)].
Definition EPP : list (Z * expr) :=
  [(6, EAdd (EShr (EVar 35) 3) (ELit 2147450880)); (27, EVar 35); (9, EVar 34); (8, EVar 36)].
Definition ERD : list (option expr) :=
  [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44);
   RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48); RVal (EVar 49); RVal (EVar 50)].
Definition btCe : cfg := CFG FB [] [EVar 1%nat] [] [].
(* the registers the epilogue may change: all but gp and tp *)
Definition EPCLOB : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Local Ltac ep_reads :=
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw ?A) 8 = Some bs /\ bytes_le_to_Z bs = bv_unsigned ?w =>
      match goal with H : cell s6a_segs _ ?A' 8 (bv_unsigned w) |- _ =>
        replace A with A' by lia; eapply cell_read_at; [exact H | rewrite Z.mod_small; [reflexivity | ]];
        pose proof (u64_range w); cbn; lia end
  end.

(* ---------------- the epilogue on the real frame ---------------- *)
(* the epilogue's opening: the state's bounds and separations, the frame's *)
Local Ltac open_ep HC HFB0 FBa :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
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
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa';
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
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]);
  let AF := fresh "AP_FbF" in
  assert (AF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]);
  let AS := fresh "AP_FbS" in
  assert (AS : apz (SHF FBa) 12 S 5968)
    by (apply (shadow_apz FBa 96 S 5968 12); [exact HAFB | exact HAS5 | lia | lia]).

(*                speed edition (proof only): BR_st_other's five side goals by their shape. A sub_franges goal goes
   straight to sub_franges_mono (it used to fail four whole-context lias first); a separation disjunction first tries
   only the apz facts that name its other region (S or PB), where bt_apz_lia tried every apz fact in turn; the bounds go
   to lia. Every old closer stays as a fallback, in the old order. *)
Local Ltac apz_with R :=
  match goal with
  | H : apz _ _ R _ |- _ => let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia]
  | H : apz R _ _ _ |- _ => let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia]
  end.
Local Ltac oth_sep :=
  lazymatch goal with
  | |- _ <= _ \/ _ + _ <= ?R => try unfold dsl_SIZE; apz_with R
  end.
Local Ltac oth_e4 HFf HFB HFBs HFL :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- sub_franges _ _ _ =>
      first [ eapply sub_franges_mono; [exact HFf | lia | lia]
            | eapply sub_franges_mono; [exact HFB | lia | lia]
            | eapply sub_franges_mono; [exact HFBs | lia | lia]
            | eapply sub_franges_mono; [exact HFL | lia | lia] ]
  | |- _ \/ _ => first [ oth_sep | lia | unfold dsl_SIZE in *; lia | bt_apz_lia | unfold dsl_SIZE; bt_apz_lia ]
  | |- _ => first [ lia | unfold dsl_SIZE in *; lia | bt_apz_lia | unfold dsl_SIZE; bt_apz_lia ]
  end.
Local Ltac oth_e HFf HFB HFBs := oth_e4 HFf HFB HFBs HFBs.
(* the walks' separations too (BtTac6a's bt_side_closer and bt_oth call bt_apz_lia): the apz facts that name one of
   the goal's two regions first, then every apz fact in turn as before *)
Local Ltac bt_apz_lia ::=
  lazymatch goal with
  | |- ?x + _ <= ?y \/ _ + _ <= _ =>
      first [ apz_with x | apz_with y
            | match goal with H : apz _ _ _ _ |- _ =>
                let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia] end ]
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia] end
  end.

(* BR across stores that miss the state, the state left as it is (no bt_upd form) *)
Local Ltac br_oth HB M oth :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      br_oth HB M1 oth;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBT" in
          pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth)); clear H1
      end
  | _ => let H := fresh "HBT" in pose proof HB as H
  end.

(* a cell under this phase's stores *)
Local Ltac cell_e :=
  repeat (first [ apply cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); try assumption.

Lemma ep_realA : forall regs regs0 m1 m Xs FBa mc,
  CIN FBa m1 m Xs -> LOCG m 0 FBa mc -> FBF FBa -> FBM m FBa -> SAV m regs0 -> getr regs0 1 = ra ->
  FBa = sa - 96 ->
  getr regs 6 = zw (SHF FBa) -> getr regs 27 = zw FBa -> getr regs 9 = zw sa -> getr regs 8 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m s6a_rom)
            (mkst R ra m' s6a_rom)
    /\ BRm m' Xs /\ trees_rod_clearA m' /\ mapped m' (sp - BT_FRAME6a) BT_FRAME6a
    /\ agree_out [(SHF FBa, 12); (FBa, 8)] m m'
    /\ (forall i, 0 <= i < 12 -> cell s6a_segs m' (SHF FBa + i) 1 0)
    /\ RESTORED R regs0 /\ getr R 1 = getr regs0 1
    /\ (forall r : reg, reg_in r EPCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m Xs FBa mc HC HLG HFB0 (MFB & MFS) HSV Hra0 Hreal P6 P27 P9 P8.
  pose proof HLG as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  pose proof HSV as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
  open_ep HC HFB0 FBa.
  pose proof (bta_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret.
  pose proof (u64_range (getr regs0 1)). pose proof (u64_range (getr regs0 8)). pose proof (u64_range (getr regs0 9)).
  pose proof (u64_range (getr regs0 18)). pose proof (u64_range (getr regs0 19)). pose proof (u64_range (getr regs0 20)).
  pose proof (u64_range (getr regs0 21)). pose proof (u64_range (getr regs0 22)). pose proof (u64_range (getr regs0 23)).
  pose proof (u64_range (getr regs0 24)). pose proof (u64_range (getr regs0 25)). pose proof (u64_range (getr regs0 26)).
  pose proof (u64_range (getr regs0 27)).
  bt_run btCe VBe 80%nat [true] (RVal (EVar 37) :: ERD) EPP
      [S; T; sa; FBa; sp; 0; bv_unsigned (getr regs0 1); bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27); 0]
      (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
  all: try ep_reads.
  assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
    by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_oth HB M ltac:(oth_e HFf HFB HFBs);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [rewrite Hra0 in Hms; rewrite ER in Hms; exact Hms|]; clear Hms;
          split; [exact HB2|]; clear HB2;
          split; [ apply (trees_rod_clearA_wr _ _ HRC);
                   repeat (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
                   apply wr_ok_refl |];
          split; [intros x Hx; repeat (apply wbytes_grows); apply MF; unfold BT_FRAME6a in Hx; exact Hx|];
          split; [ repeat (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
                   apply agree_out_refl |]
      end
  end.
  split.
  { intros i Hi.
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
                 \/ i = 11) by lia.
    destruct Ei as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]; cell_e. }
  split; [unfold RESTORED; bt_regs_of HR Hfr|].
  all: try (apply zw_u).
  split; [bt_reg1 HR Hfr; try (apply zw_u) | bt_fr_weak Hfr].
Qed.

(* ---------------- the epilogue on the fake frame ---------------- *)
(* the fake frame's facts the epilogue uses beyond FBF: the whole 128-byte frame, its 16 shadow bytes, the slot flag's
   address at +120 and the flag byte *)
Definition FKE (m : word -> option byte) (FBa flagp : Z) : Prop :=
  amem_rng FBa 128 /\ rng RNG FBa 128 /\ apz FBa 128 (sp - 4608) 4608 /\ apz PB PBL (SHF FBa) 16
  /\ sub_franges F (SHF FBa) 16 /\ rng RNG (SHF FBa) 16 /\ mapped m (SHF FBa) 16
  /\ cell s6a_segs m (FBa + 120) 8 flagp
  /\ amem_rng flagp 1 /\ AddrA.img_hi <= flagp /\ sub_franges F flagp 1 /\ rng RNG flagp 1 /\ mapped m flagp 1
  /\ apz S 5968 flagp 1 /\ apz PB PBL flagp 1 /\ apz flagp 1 (sp - 4608) 4608 /\ apz flagp 1 FBa 128.

Lemma ep_fakeA : forall regs regs0 m1 m Xs FBa mc flagp,
  CIN FBa m1 m Xs -> LOCG m FBa FBa mc -> FBF FBa -> FBM m FBa -> FKE m FBa flagp -> SAV m regs0 ->
  getr regs0 1 = ra ->
  getr regs 6 = zw (SHF FBa) -> getr regs 27 = zw FBa -> getr regs 9 = zw sa -> getr regs 8 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m s6a_rom)
            (mkst R ra m' s6a_rom)
    /\ BRm m' Xs /\ trees_rod_clearA m' /\ mapped m' (sp - BT_FRAME6a) BT_FRAME6a
    /\ agree_out [(SHF FBa, 16); (FBa, 8); (flagp, 1)] m m'
    /\ cell s6a_segs m' flagp 1 0
    /\ RESTORED R regs0 /\ getr R 1 = getr regs0 1
    /\ (forall r : reg, reg_in r EPCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m Xs FBa mc flagp HC HLG HFB0 (MFB & MFS) HFK HSV Hra0 P6 P27 P9 P8.
  pose proof HLG as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  pose proof HSV as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
  pose proof HFK as (HA128 & RFK & APKW & APKP & HFK16 & RFK16 & MFK16 & CFL & HAL & HIL & HFL & RFL & MFL & APLS & APLP
                     & APLW & APLF).
  open_ep HC HFB0 FBa.
  assert (APK16W : apz (SHF FBa) 16 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 128 (sp - 4608) 4608 16); [exact HA128 | exact HAF5 | lia | lia]).
  assert (APK16F : apz (SHF FBa) 16 FBa 128)
    by (apply (shadow_apz FBa 128 FBa 128 16); [exact HA128 | exact HA128 | lia | lia]).
  assert (APK16S : apz (SHF FBa) 16 S 5968)
    by (apply (shadow_apz FBa 128 S 5968 16); [exact HA128 | exact HAS5 | lia | lia]).
  assert (APK16L : apz (SHF FBa) 16 flagp 1)
    by (apply (shadow_apz FBa 128 flagp 1 16); [exact HA128 | exact HAL | lia | lia]).
  assert (BFL : 0 <= flagp /\ flagp + 1 <= 2 ^ 47) by (clear - HAL; unfold amem_rng, SHB, HIGHMEM_LO in HAL; lia).
  pose proof (bta_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret.
  pose proof (u64_range (getr regs0 1)). pose proof (u64_range (getr regs0 8)). pose proof (u64_range (getr regs0 9)).
  pose proof (u64_range (getr regs0 18)). pose proof (u64_range (getr regs0 19)). pose proof (u64_range (getr regs0 20)).
  pose proof (u64_range (getr regs0 21)). pose proof (u64_range (getr regs0 22)). pose proof (u64_range (getr regs0 23)).
  pose proof (u64_range (getr regs0 24)). pose proof (u64_range (getr regs0 25)). pose proof (u64_range (getr regs0 26)).
  pose proof (u64_range (getr regs0 27)).
  bt_run btCe VBe 120%nat [false] (RVal (EVar 37) :: RVal (EVar 51) :: ERD) EPP
      [S; T; sa; FBa; sp; FBa; bv_unsigned (getr regs0 1); bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27); flagp]
      (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
  all: try ep_reads.
  assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
    by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_oth HB M ltac:(oth_e4 HFf HFB HFK16 HFL);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [rewrite Hra0 in Hms; rewrite ER in Hms; exact Hms|]; clear Hms;
          split; [exact HB2|]; clear HB2;
          split; [ apply (trees_rod_clearA_wr _ _ HRC);
                   repeat (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia
                                     | apply MFL; lia]
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
                   apply wr_ok_refl |];
          split; [intros x Hx; repeat (apply wbytes_grows); apply MF; unfold BT_FRAME6a in Hx; exact Hx|];
          split; [ repeat (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ]);
                   apply agree_out_refl |]
      end
  end.
  split; [cell_e|].
  split; [unfold RESTORED; bt_regs_of HR Hfr|].
  all: try (apply zw_u).
  split; [bt_reg1 HR Hfr; try (apply zw_u) | bt_fr_weak Hfr].
Qed.

End Walk.
End FXG.
