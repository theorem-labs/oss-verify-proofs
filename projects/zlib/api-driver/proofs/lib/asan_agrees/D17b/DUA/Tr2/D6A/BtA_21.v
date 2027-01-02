(*                           (                       ; planner               's written             ;           ): C5 DUA
   relabel of the UNREPLAYED 11-15 ASan text       D17b/D6A/BtA_21.v by port_r4 (          ) + retarget_r5 (      AddrA ->
   r2 AddrA, qualifier AddrA). RETARGET notes: no image value in this text (retarget: no change). Statements: the 11-15
   statements with module paths renamed only. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 21: gen_codes as one phase (+0x1624 ..
   +0x1928), next_code's two halves (BtA_18) and the code loop (BtA_19) against the model's gen_codes; U's
   BuildTree6u_10.i_phase. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_19.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation FBM := BtA_18.FBM.
Local Abbreviation CIN := (BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation GCB := (BtA_18.GCB S sa t).

(* the registers the phase may change *)
Definition CLOBGC : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17]%bv.

Lemma c_phaseGA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa MC ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 -> 0 <= MC < E ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) -> arr_len DL = tsize t ->
  (forall i, 0 <= i <= MC -> 0 <= arr_get DL i <= 15) -> arr_len FC = tsize t ->
  FBF FBa -> FBM m FBa ->
  getr regs 24 = zw (S + 2976) -> getr regs 26 = zw 2147450880 -> getr regs 9 = zw sa -> getr regs 18 = zw T ->
  getr regs 27 = zw FBa ->
  exists R m' FC',
    gen_codes (U FC DL HP HL HM DP BC OL SL MC) t MC = U FC' DL HP HL HM DP BC OL SL MC
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1624)) : word) m s6a_rom)
               (mkst R ((waddr! (AddrA.f_build_tree + 0x1928)) : word) m' s6a_rom)
    /\ CIN FBa m' m' (U FC' DL HP HL HM DP BC OL SL MC)
    /\ LOCG m' Fv FBa MC /\ FBM m' FBa /\ GCB R FBa MC
    /\ agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m'
    /\ (forall r : reg, reg_in r CLOBGC = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa HC HZ HLG RBC LBC Hmc RDL LDL Hlen LFC HFB0 HFM
         P24 P26 P9 P18 P27.
  pose proof (BuildTree6u_1.elems_range t) as He.
  destruct (BtA_18.c_pro1A F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa MC
              HC HZ HLG RBC LBC HFB0 HFM P24 P26 P9 P18 P27)
    as (R1 & m2 & Hms1 & HC1 & HZ1 & HPRE & HNS & HLG1 & HFM1 & HR1 & HAG1 & Hfr1).
  destruct (BtA_18.c_pro2A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m2 m2 FC DL HP HL HM DP BC OL SL MC Fv FBa MC
              HC1 HZ1 HPRE HNS HLG1 RBC LBC ltac:(lia) HFB0 HFM1 HR1)
    as (R2 & m3 & Hms2 & HC2 & HNC & HNS2 & HLG2 & HFM2 & HR2 & Hfr2).
  destruct (NC_spec BC RBC) as (LNC & _).
  assert (HG : BtA_19.GI9 F mem0 S p PBL ds sp t DL HP HL HM DP BC OL SL MC FBa m2 m3 FC (NC BC)).
  { split; [exact HC2|]. split; [exact LFC|]. split; [exact HNS2|]. split; [exact HFM2|].
    split; [exact HNC|]. split; [exact LNC|]. intros i Hi. apply NC_range; [exact RBC | exact Hi]. }
  destruct (BtA_19.loop_runA F mem0 mem S p PBL ds ra sp sa t RNG HH DL HP HL HM DP BC OL SL MC FBa MC
              Hmc RDL LDL Hlen HFB0 (Datatypes.S (Z.to_nat MC)) 0 R2 m2 m3 FC (NC BC)
              eq_refl HG HZ1 HR2 ltac:(lia) ltac:(lia))
    as (R3 & m4 & a3 & nc3 & Hms3 & E3 & HG3 & HGB3 & Hfr3).
  destruct HG3 as (HC3 & _ & _ & HFM3 & _).
  pose proof HC3 as (HB3 & HRC3 & HAG3 & MF3).
  pose proof HFB0 as (_ & _ & HAFB & _ & _ & Ap3 & _).
  assert (HAG3' : agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m2 m4).
  { apply (agree_out_weaken _ _ m2 m4 HAG3). intros x Hx. cbn [in_franges BtA_18.GC] in *. tauto. }
  exists R3, m4, a3.
  split.
  { unfold gen_codes. rewrite bt_bl_count. fold (NC BC).
    replace (Z.to_nat (MC + 1)) with (Datatypes.S (Z.to_nat MC)) by lia. exact E3. }
  split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
  split; [split; [exact HB3 | split; [exact HRC3 | split; [apply agree_out_refl | exact MF3]]]|].
  split; [exact (BtA_18.locg_keep_out F mem0 mem S p PBL ds ra sp sa t RNG HH m2 m4 FBa Fv MC HAG3' Ap3 HAFB HLG1)|].
  split; [exact HFM3|].
  split; [exact HGB3|].
  split; [exact (agree_out_trans _ _ _ _ HAG1 HAG3')|].
  intros r Hr.
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
