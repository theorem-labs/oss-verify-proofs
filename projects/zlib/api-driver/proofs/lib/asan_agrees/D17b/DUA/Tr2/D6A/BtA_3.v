(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 3: the d phase's prologue (+0x334 ..
   +0x39c): desc->max_code = max_code, the spills the set-up loop and gen_bitlen / gen_codes reload (&bl_count, the
   frame, &next_code, max_code, &desc->max_code, the granule-offset bound 7), n = heap_len / 2; the head of the
   pqdownheap set-up loop, whose inlined pqdownheap is part 4. The twin of                  's d_pro. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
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

Local Abbreviation dsc_off_val := (BuildTree6u_1.dsc_off_val t).

(* the registers at the d phase's entry, +0x334: heap_len, max_code, sa, the shadow base, the frame, heap_len's granule
   offset 4, &heap_len and its shadow byte, the tree, the static tree, &opt_len, &heap_max and its shadow byte, elems *)
Definition DREGS (R : bvmap 5 word) (hl mc FBa : Z) : Prop :=
  getr R 12 = zw hl /\ getr R 27 = zw mc /\ getr R 9 = zw sa /\ getr R 26 = zw 2147450880 /\ getr R 25 = zw FBa
  /\ getr R 15 = zw 4 /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300)
  /\ getr R 18 = zw T /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912) /\ getr R 24 = zw (S + 5304)
  /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880) /\ getr R 29 = zw E.

(* at the set-up loop's head, +0x39c, with n = heap_len / 2: x10 = n, x5 = 1, &depth, &heap, &desc->max_code,
   the granule bound 7, and DREGS's others *)
Definition Q0REGS (R : bvmap 5 word) (n FBa : Z) : Prop :=
  getr R 10 = zw n /\ getr R 5 = zw 1 /\ getr R 12 = zw (S + 5308) /\ getr R 27 = zw (S + 3008)
  /\ getr R 14 = zw (S + dsc_off t + 8) /\ getr R 15 = zw 7 /\ getr R 9 = zw sa /\ getr R 26 = zw 2147450880
  /\ getr R 25 = zw FBa /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300)
  /\ getr R 18 = zw T /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912) /\ getr R 24 = zw (S + 5304)
  /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880) /\ getr R 29 = zw E.

(* the d phase's spills: &desc->max_code's shadow byte, &bl_count, the frame, &next_code, max_code, &desc->max_code,
   the granule bound 7 *)
Definition LOC3 (m : word -> option byte) (FBa mc : Z) : Prop :=
  cell s6a_segs m (sa + 72) 8 ((S + dsc_off t + 8) / 2 ^ 3 + 2147450880) /\ cell s6a_segs m (sa + 136) 8 (S + 2976)
  /\ cell s6a_segs m (sa + 112) 8 FBa /\ cell s6a_segs m (sa + 40) 8 (FBa + 32) /\ cell s6a_segs m (sa + 48) 8 mc
  /\ cell s6a_segs m (sa + 80) 8 (S + dsc_off t + 8) /\ cell s6a_segs m (sa + 32) 8 7.

Definition DP0 : Z := (addr! (AddrA.f_build_tree + 0x39c)).
Definition btCd0 : cfg := CFG FB [] [EVar 1%nat] [DP0] [].
(* EVar 32 S, 33 T, 34 heap_len, 35 max_code, 36 sa, 37 the frame, 38 &desc *)
Definition VBd0 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 63)].
Definition PPd0 : list (Z * expr) :=
  [(9, EVar 36); (26, ELit 2147450880); (25, EVar 37); (27, EVar 35); (12, EVar 34); (15, ELit 4)].
Definition CLOBD : list reg := [5; 6; 10; 12; 13; 14; 15; 27]%bv.

Lemma d_proA : forall regs m1 m FC DL HP hl HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  2 <= hl <= 572 -> 0 <= mc < 600 -> 0 <= FBa < 2 ^ 63 ->
  DREGS regs hl mc FBa ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x334)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m' s6a_rom)
    /\ CI m' m' (U FC DL HP hl HM DP BC OL SL mc) /\ shz0 s6a_segs m' S dsl_SIZE
    /\ LOC m' Fv FBa /\ LOC3 m' FBa mc
    /\ Q0REGS R (hl / 2) FBa
    /\ agree_out [(S, dsl_SIZE); (sa, 184)] m m'
    /\ (forall r : reg, reg_in r CLOBD = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC mc Fv FBa HC HZ HL0 Hhl Hmc HFBa HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  clear HAG0.
  open_ci HC HZ.
  assert (AGW : Forall (fun r => amem_rng (fst r) (snd r)) [(S, dsl_SIZE); (sa, 184)]).
  { pose proof HAS as X1. pose proof HAF as X2. unfold amem_rng, BT_FRAME6a, dsl_SIZE in *.
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  pose proof dsc_off_val as (Hdo & Hdo8).
  destruct HR0 as (P12 & P27 & P9 & P26 & P25 & P15 & P28 & P11 & P18 & P16 & P20 & P24 & P30 & P29).
  run btCd0 VBd0 40%nat [true]
      [RVal (EVar 38); RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 2047)); RVal (EVar 32)]
      PPd0 [S; T; hl; mc; sa; FBa; S + dsc_off t] FC DL HP DP BC.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M [KOther; KOther; KOther; KOther; KOther; KOther; KMc; KOther] ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
      end
  end.
  (* the stores' summary first: it carries the state's zero shadow *)
  lazymatch goal with
  | |- context [LOC3 ?M _ _] =>
      assert (AGM : agree_out [(S, dsl_SIZE); (sa, 184)] m M)
        by (repeat (apply agree_out_wbytes;
                    [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                      | rewrite ?length_Z_to_le_bytes;
                        first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                              | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
            apply agree_out_refl)
  end.
  split.
  { apply (shz0_agree s6a_segs _ m _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ].
    apply shadow_disj_list; [exact AGW | exact HAS | unfold dsl_SIZE; lia]. }
  split.
  { unfold LOC. repeat split.
    all: repeat (first [ apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | bt_apz_lia] ] ]); assumption. }
  split.
  { unfold LOC3. repeat split.
    all: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | bt_apz_lia] ] ]). }
  split; [unfold Q0REGS; bt_regs_of HR Hfr|].
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

End Walk.
End FXG.
