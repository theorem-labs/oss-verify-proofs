(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 d1d3409e105e205f5ec334aa7a13db39 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 10: the main loop's prologue (+0x68c,
   two spills), then after the main loop (+0xef8) heap[          ] = heap[1], and gen_bitlen's prologue (desc's tree
   and max_code, stat_desc's static tree, extra bits, base and max_length; extra bits is spilled to slot 128) up to
   its call of __asan_memset(&bl_count, 0, 32) (+0xff0). The blocks that write spills restart the invariant (CI m' m')
   and carry the spills as cells. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_5.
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
Local Abbreviation QPRE := (BtA_4.QPRE S sa t).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t).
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

Lemma spill_keep2 : forall m1 m a v, agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 184 ->
  cell s6a_segs m1 a 8 v -> cell s6a_segs m a 8 v.
Proof. exact (BtA_1.spill_keep F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.

Lemma LOC3_keep : forall m1 m FBa mc, agree_out GB m1 m -> LOC3 m1 FBa mc -> LOC3 m FBa mc.
Proof.
  intros m1 m FBa mc HAG (C1 & C2 & C3 & C4 & C5 & C6 & C7). pose proof Hsa as Hsa'.
  repeat split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

(* the two ranges a spilling block writes: the state and the spill slots *)
Lemma AGW_am : Forall (fun r => amem_rng (fst r) (snd r)) [(S, dsl_SIZE); (sa, 184)].
Proof.
  pose proof HAS as X1. pose proof HAF as X2. pose proof Hsa as X3. unfold amem_rng, BT_FRAME6a, dsl_SIZE in *.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

(* the stores of a spilling block, summed up: inside the state and the spill slots *)
Local Ltac ag_spill :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.

(* a cell the block did not write: past each store *)
Local Ltac cell_past :=
  repeat (first [ apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); assumption.

(* a cell the block wrote: the last store over it *)
Local Ltac cell_wrote :=
  repeat (first [ apply cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]).

(* the end of a spilling block: the restarted invariant, the stores' summary, the zero shadow of the state *)
Local Ltac spill_fin m0 Hms HB HRC MS MP MF HFf ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          let AGM := fresh "AGM" in
          assert (AGM : agree_out [(S, dsl_SIZE); (sa, 184)] m0 M) by ag_spill
      end
  end.

Local Ltac shz_fin AGM HSZ :=
  apply (shz0_agree s6a_segs _ _ _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ];
  apply shadow_disj_list; [exact AGW_am | exact HAS | unfold dsl_SIZE; lia].

(* ---------------- the main loop's prologue, +0x68c .. +0x6d4 ---------------- *)
(* &heap[1] = &bl_count + 36 and its shadow byte, heap_len, &depth, 1; two spills (slots 16 and 24: the granule bounds
   the shadow checks' slow paths compare), so the invariant restarts here *)
Definition MH : Z := (addr! (AddrA.f_build_tree + 0x6d4)).
Definition btCm : cfg := CFG FB [] [EVar 1%nat] [MH] [].
(* EVar 32 S, 33 T, 34 heap_len, 35 elems, 36 sa *)
Definition VBm : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63)].
Definition CLOBM : list reg := [6; 7; 10; 12; 13; 15; 17]%bv.

Lemma m_proA : forall regs m1 m FC DL HP hl HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa -> LOC3 m1 FBa mc ->
  0 <= hl < 600 ->
  QPRE regs 0 -> getr regs 29 = zw E -> getr regs 24 = zw (S + 5304)
  -> getr regs 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x68c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m' s6a_rom)
    /\ CI m' m' (U FC DL HP hl HM DP BC OL SL MC) /\ shz0 s6a_segs m' S dsl_SIZE
    /\ LOC m' Fv FBa /\ LOC3 m' FBa mc
    /\ MREGS R hl E
    /\ agree_out [(S, dsl_SIZE); (sa, 184)] m m'
    /\ (forall r : reg, reg_in r CLOBM = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC Fv FBa mc HC HZ HL0 HL3 Hhl HR0 P29 P24 P30.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  pose proof (LOC3_keep m1 m FBa mc HAG0 HL3) as (D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  open_ci HC HZ.
  pose proof dsc_off_val as (Hdo & Hdo8).
  destruct HR0 as (P10 & P5 & P12 & P27 & P11 & P28 & P26 & P18 & P9).
  run btCm VBm 30%nat [true]
      [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 2976)); RVal (EVar 34); RVal (EVar 32)]
      [(28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (9, EVar 36);
       (11, EAdd (EVar 32) (ELit 5300)); (26, ELit 2147450880)]
      [S; T; hl; E; sa] FC DL HP DP BC.
  spill_fin m Hms HB HRC MS MP MF HFf [KOther; KOther].
  split; [shz_fin AGM HSZ|].
  split; [unfold LOC; repeat split; cell_past|].
  split; [unfold BtA_3.LOC3; repeat split; cell_past|].
  split; [unfold BtA_5.MREGS; bt_regs_of HR Hfr|].
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

(* ---------------- after the main loop, +0xef8 .. +0xf3c: heap[          ] = heap[1] ---------------- *)
Definition G1 : Z := (addr! (AddrA.f_build_tree + 0xf3c)).
Definition btCg1 : cfg := CFG FB [] [EVar 1%nat] [G1] [].
(* EVar 32 S, 33 T, 34 heap_max, 35 node, 36 sa, 37 &desc *)
Definition VBg1 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63)].
Definition GP1 : list (Z * expr) :=
  [(6, EAdd (EShr (EAdd (EVar 32) (ELit 3012)) 3) (ELit 2147450880));
   (30, EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880));
   (13, EAdd (EVar 32) (ELit 3012)); (9, EVar 36); (24, EAdd (EVar 32) (ELit 5304));
   (27, EAdd (EVar 32) (ELit 3008)); (26, ELit 2147450880)].

(* at +0xf3c: &desc's shadow byte, sa, the shadow base, &heap_max, &heap *)
Definition G1REGS (R : bvmap 5 word) : Prop :=
  getr R 14 = zw ((S + dsc_off t) / 2 ^ 3 + 2147450880) /\ getr R 9 = zw sa /\ getr R 26 = zw 2147450880
  /\ getr R 24 = zw (S + 5304) /\ getr R 27 = zw (S + 3008).
Definition CLOBG1 : list reg := [10; 11; 12; 14]%bv.

Lemma g1A : forall regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa node,
  CI m1 m (U FC DL HP 1 HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  arr_len HP = 573 -> 0 <= arr_get HP 1 < 573 -> 2 <= HM <= 571 -> 0 <= node < 600 ->
  MREGS regs 1 node ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xef8)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xf3c)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP BC OL SL MC)
    /\ G1REGS R
    /\ (forall r : reg, reg_in r CLOBG1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa node HC HZ HL0 HLh Hh1 Hhm Hnode HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  clear HAG0.
  open_ci HC HZ.
  pose proof dsc_off_val as (Hdo & Hdo8).
  destruct HR0 as (P15 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30).
  assert (V1 : hv HP 1 = arr_get HP 1) by (apply hv_get; lia).
  assert (BD0 : 0 <= (S + dsc_off t) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  run btCg1 VBg1 30%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 1)); RVal (EAdd (EShr (EVar 37) 3) (ELit 2147450880));
       RVal (EVar 34); RVal (ELit 0)]
      GP1 [S; T; HM; node; sa; S + dsc_off t] FC DL HP DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold G1REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  all: cbn [BuildTree6u_1.stF]; rewrite V1; reflexivity.
Qed.

(* ---------------- gen_bitlen's prologue, +0xf3c .. __asan_memset(&bl_count, 0, 32) ---------------- *)
(* desc's tree, &desc->max_code and max_code, stat_desc and its static tree, extra bits (spilled to slot 128),
   extra_base and max_length, each read through its shadow check; then the call *)

(* gen_bitlen's spills: LOC's but slot 128, which holds the extra bits table now, and LOC3's *)
Definition LOCG (m : word -> option byte) (Fv FBa mc : Z) : Prop :=
  cell s6a_segs m (sa + 120) 8 (S + 2047) /\ cell s6a_segs m (sa + 144) 8 S /\ cell s6a_segs m (sa + 152) 8 (S + 5920)
  /\ cell s6a_segs m (sa + 128) 8 (EXP R6a t) /\ cell s6a_segs m (sa + 64) 8 Fv
  /\ cell s6a_segs m (sa + 56) 8 (FBa / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 88) 8 ((S + dsc_off t) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 96) 8 ((S + dsc_off t + 16) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 104) 8 (S + dsc_off t + 16)
  /\ LOC3 m FBa mc.

Lemma LOCG_keep : forall m1 m Fv FBa mc, agree_out GB m1 m -> LOCG m1 Fv FBa mc -> LOCG m Fv FBa mc.
Proof.
  intros m1 m Fv FBa mc HAG (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). pose proof Hsa as Hsa'.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]];
    try (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
  exact (LOC3_keep m1 m FBa mc HAG C10).
Qed.

(* the static descriptor's fields and where it lies: apart from the state and the frame *)
Local Ltac open_desc HB HRC MS MF :=
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrA.d_static_l_desc | TD => AddrA.d_static_d_desc | TB => AddrA.d_static_bl_desc end)
    with (SDAa t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in
  let Cml := fresh "Cml" in
  destruct (sdescA_cells s6a_segs _ trodA_ok6a HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  let RODS := fresh "RODS" in
  pose proof (mapped_rodA_apart s6a_segs _ S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rodA_apart s6a_segs _ (sp - 4608) 4608 trodA_ok6a HRC MF ltac:(lia) ltac:(lia)) as RODF;
  unfold SDL_A in RODS, RODF;
  let HSDA := fresh "HSDA" in
  assert (HSDA : AddrA.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= AddrA.d_static_bl_desc + 0x20) by (destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia);
  let HAD := fresh "HAD" in assert (HAD : amem_rng (SDAa t) 32) by (unfold amem_rng, SHB; lia);
  let HSTP := fresh "HSTP" in assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia);
  let HEXP := fresh "HEXP" in assert (HEXP : 0 <= EXP R6a t < 2 ^ 32) by (destruct t; cbn; lia);
  let ASD := fresh "AP_SD" in
  assert (ASD : apz S 5968 AddrA.d_static_l_desc 160) by (unfold apz; destruct RODS as [_ X]; lia);
  let AFD := fresh "AP_FD" in
  assert (AFD : apz (sp - 4608) 4608 AddrA.d_static_l_desc 160) by (unfold apz; destruct RODF as [_ X]; lia);
  clear RODS RODF.

Definition btCg3 : cfg := CFG FB [] [EVar 1%nat] [(addr! AddrA.f___asan_memset)] [].
(* EVar 32 S, 33 T, 34 sa, 35 &desc, 36 the static descriptor, 37 its static tree, 38 its extra bits, 39 extra_base,
   40 max_length, 41 max_code *)
Definition VBg3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32); (37%nat, 2 ^ 32);
   (38%nat, 2 ^ 32); (39%nat, 300); (40%nat, 16); (41%nat, 600)].

(* at __asan_memset's entry: dst = &bl_count, 0, 32, ra = +0xff4; the tree, max_code, the static tree, extra_base,
   max_length, and G1REGS's sa, shadow base, &heap_max, &heap *)
Definition G3REGS (R : bvmap 5 word) (MC : Z) : Prop :=
  getr R 10 = zw (S + 2976) /\ getr R 11 = zw 0 /\ getr R 12 = zw 32
  /\ getr R 1 = zw (addr! (AddrA.f_build_tree + 0xff4))
  /\ getr R 23 = zw T /\ getr R 25 = zw MC /\ getr R 21 = zw (STP R6a t) /\ getr R 19 = zw (sd_extra_base t)
  /\ getr R 22 = zw (sd_max_length t)
  /\ getr R 9 = zw sa /\ getr R 26 = zw 2147450880 /\ getr R 24 = zw (S + 5304) /\ getr R 27 = zw (S + 3008).
Definition CLOBG3 : list reg := [1; 10; 11; 12; 13; 14; 19; 21; 22; 23; 25]%bv.

Lemma g3A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa -> LOC3 m1 FBa mc ->
  shz0 s6a_segs m (SDAa t) 32 -> 0 <= MC < 573 ->
  (* the descriptors' shadow: TreesApiF6a's rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO), computed *)
  rng RNG (AddrA.d_static_l_desc / 2 ^ 3 + 2147450880) 25 ->
  G1REGS regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xf3c)) : word) m s6a_rom)
            (mkst R ((waddr! AddrA.f___asan_memset) : word) m' s6a_rom)
    /\ CI m' m' (U FC DL HP HL HM DP BC OL SL MC) /\ shz0 s6a_segs m' S dsl_SIZE
    /\ LOCG m' Fv FBa mc
    /\ G3REGS R MC
    /\ agree_out [(S, dsl_SIZE); (sa, 184)] m m'
    /\ (forall r : reg, reg_in r CLOBG3 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HL0 HL3 HSD Hmc HRDs HR0.
  pose proof (bta_rI _ _ _ _ _ _ _ _ _ _ _ HH) as HRI.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  pose proof (LOC3_keep m1 m FBa mc HAG0 HL3) as (D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  open_ci HC HZ.
  open_desc HB HRC MS MF.
  pose proof dsc_off_val as (Hdo & Hdo8).
  assert (Hml : 7 <= sd_max_length t <= 15) by (destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia).
  assert (Hbase : 0 <= sd_extra_base t < 300)
    by (destruct t; cbn; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia).
  destruct HR0 as (P14 & P9 & P26 & P24 & P27).
  assert (BD8 : 0 <= (S + dsc_off t + 8) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  assert (BD16 : 0 <= (S + dsc_off t + 16) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  run btCg3 VBg3 60%nat [true; false; true; true; true; false; false]
      [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 35) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 35); RVal (EVar 33); RVal (EAdd (EVar 35) (ELit 8));
       RVal (EAdd (EShr (EAdd (EVar 35) (ELit 16)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35) (ELit 16)); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41); RVal (ELit 0);
       RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 40);
       RVal (EAdd (EVar 32) (ELit 2976))]
      [(14, EAdd (EShr (EVar 35) 3) (ELit 2147450880)); (9, EVar 34); (26, ELit 2147450880)]
      [S; T; sa; S + dsc_off t; SDAa t; STP R6a t; EXP R6a t; sd_extra_base t; sd_max_length t; MC]
      FC DL HP DP BC.
  spill_fin m Hms HB HRC MS MP MF HFf [KOther].
  split; [shz_fin AGM HSZ|].
  split; [unfold LOCG; split; [cell_past|]; split; [cell_past|]; split; [cell_past|]; split; [cell_wrote|];
          repeat split; cell_past|].
  split; [unfold G3REGS; bt_regs_of HR Hfr|].
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

End Walk.
End FXG.
