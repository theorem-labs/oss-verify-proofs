(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 7be993fe48725fb63f5029dc4b6bdd84 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 18: gen_codes' first half (+0x1624 ..
   +0x187c; U's BuildTree6u_10 pro_blk): next_code's shadow cleared (it lives in the frame, poisoned f8 until here),
   next_code[1..15] computed from bl_count into the frame. NEW. *)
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
            first [ eapply bc_readA;
                    [ eassumption | lia
                    | first [ lia | match goal with H : forall i, 0 <= i < 16 -> _ |- _ => apply H; lia end ]
                    | lia ]
                  | bt_vfix; rewrite ?(szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.



Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).

(* the frame's facts gen_codes and the epilogue take: where it lies, apart from the state, the pending buffer and the
   spills; it and its shadow inside F and the footprint *)
Definition FBF (FBa : Z) : Prop :=
  FBa mod 32 = 0 /\ AddrA.img_hi <= FBa /\ amem_rng FBa 96
  /\ apz S 5968 FBa 96 /\ apz PB PBL FBa 96 /\ apz FBa 96 sa 184
  /\ apz S 5968 (SHF FBa) 12 /\ apz PB PBL (SHF FBa) 12
  /\ sub_franges F FBa 96 /\ sub_franges F (SHF FBa) 12
  /\ rng RNG FBa 96 /\ rng RNG (SHF FBa) 12.
Definition FBM (m : word -> option byte) (FBa : Z) : Prop := mapped m FBa 96 /\ mapped m (SHF FBa) 12.

(* gen_codes' invariant: the loops write the state and next_code (FBa + 32, 32 bytes) *)
Definition GC (FBa : Z) : franges := [(S, dsl_SIZE); (FBa + 32, 32)].
Definition CIN (FBa : Z) (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ trees_rod_clearA m /\ agree_out (GC FBa) m1 m /\ mapped m (sp - BT_FRAME6a) BT_FRAME6a.

(* next_code[1..15] in the frame, and its shadow cleared *)
Definition NCX (m : word -> option byte) (FBa : Z) (nc : arr) : Prop :=
  forall i, 1 <= i <= 15 -> cell s6a_segs m (FBa + 32 + 2 * i) 2 (arr_get nc i).
Definition NSH (m : word -> option byte) (FBa : Z) : Prop :=
  cell s6a_segs m (SHF FBa + 4) 1 0 /\ cell s6a_segs m (SHF FBa + 5) 1 0
  /\ cell s6a_segs m (SHF FBa + 6) 1 0 /\ cell s6a_segs m (SHF FBa + 7) 1 0.

Lemma nsh_read : forall m FBa x a, NSH m FBa -> FBa mod 32 = 0 -> 0 <= FBa -> FBa + 32 <= x < FBa + 64 ->
  a = x / 2 ^ 3 + 2147450880 ->
  exists bs, rdn s6a_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof.
  intros m FBa x a (N4 & N5 & N6 & N7) H32 H0 Hx ->.
  assert (E : x / 2 ^ 3 = FBa / 2 ^ 3 + 4 \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 5 \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 6
              \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 7) by (clear - H32 H0 Hx; Z.div_mod_to_equations; lia).
  destruct E as [E|[E|[E|E]]]; rewrite E; rewrite <- Z.add_assoc, (Z.add_comm _ 2147450880), Z.add_assoc;
    (eapply (cell_read_at s6a_segs m _ 1 0 0); [eassumption | reflexivity]).
Qed.

(* PRE9 (U's): next_code's first k - 1 entries written *)
Definition PRE9 (m : word -> option byte) (FBa : Z) (BC : arr) (k : Z) : Prop :=
  forall i, 1 <= i < k -> cell s6a_segs m (FBa + 32 + 2 * i) 2 (arr_get (NC BC) i).

Lemma PRE9_write : forall m FBa BC (k : nat) a0 v',
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> 0 <= FBa -> FBa + 96 <= 2 ^ 64 ->
  PRE9 m FBa BC (Z.of_nat k) -> (1 <= k <= 15)%nat -> a0 = FBa + 32 + 2 * Z.of_nat k ->
  v' mod 2 ^ 16 = gcode (pb BC) k mod 2 ^ 16 ->
  PRE9 (wbytes m (zw a0) (Z_to_le_bytes 2 v')) FBa BC (Z.of_nat k + 1).
Proof.
  intros m FBa BC k a0 v' RBC H0 H1 Hnc Hk -> Ev. unfold PRE9 in *.
  intros i Hi. destruct (Z.eq_dec i (Z.of_nat k)) as [->|Hne].
  - replace (Z_to_le_bytes 2 v') with (Z_to_le_bytes 2 (arr_get (NC BC) (Z.of_nat k))).
    { apply cell_write_same; cbn; lia. }
    apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16). rewrite Ev.
    rewrite (proj2 (NC_spec BC RBC) k) by lia.
    rewrite (gcode_ext (pb BC) (arr_get BC)) by (intros q Hq; unfold pb; apply Z.mod_small; apply RBC; lia).
    rewrite wrap16_mod. apply Z.mod_mod. lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). apply Hnc. lia.
Qed.

(* U's BuildTree6u_10 eqm lemmas: next_code's values mod 2^16 *)
Lemma eqm_addA : forall M a a' b b', M <> 0 -> a mod M = a' mod M -> b mod M = b' mod M -> (a + b) mod M = (a' + b') mod M.
Proof. intros M a a' b b' HM Ha Hb. rewrite (Z.add_mod a b M HM), (Z.add_mod a' b' M HM), Ha, Hb. reflexivity. Qed.
Lemma eqm_add_commA : forall M a a' b b', M <> 0 -> a mod M = b' mod M -> b mod M = a' mod M -> (a + b) mod M = (a' + b') mod M.
Proof. intros M a a' b b' HM Ha Hb. rewrite (Z.add_comm a' b'). apply eqm_addA; assumption. Qed.
Lemma eqm_mulA : forall M a a' c, M <> 0 -> a mod M = a' mod M -> (a * c) mod M = (a' * c) mod M.
Proof. intros M a a' c HM Ha. rewrite (Z.mul_mod a c M HM), (Z.mul_mod a' c M HM), Ha. reflexivity. Qed.
Lemma eqm_sx16A : forall a a', a mod 2 ^ 16 = a' mod 2 ^ 16 -> szwrap 16 a mod 2 ^ 16 = a' mod 2 ^ 16.
Proof using S sa. intros a a' Ha. rewrite szwrap_eqm by lia. exact Ha. Qed.

Ltac eqm16A :=
  first [ reflexivity
        | apply eqm_sx16A; eqm16A
        | apply eqm_mulA; [lia | eqm16A]
        | apply eqm_addA; [lia | solve [eqm16A] | solve [eqm16A]]
        | apply eqm_add_commA; [lia | solve [eqm16A] | solve [eqm16A]] ].

(* the loop's registers at its head (+0x187c): &next_code, the frame's shadow byte, max_code + 1, 1, the tree, the
   shadow base, sa, the frame; and n *)
Definition GCB (R : bvmap 5 word) (FBa mc : Z) : Prop :=
  getr R 7 = zw (FBa + 32) /\ getr R 6 = zw (SHF FBa) /\ getr R 13 = zw (mc + 1) /\ getr R 14 = zw 1
  /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880 /\ getr R 9 = zw sa /\ getr R 27 = zw FBa.
Definition HREGS (R : bvmap 5 word) (FBa mc n : Z) : Prop := GCB R FBa mc /\ getr R 12 = zw n.

Local Ltac cregs HR Hfr := unfold HREGS, GCB; bt_regs_of HR Hfr.

(* the state's zero shadow across writes to the state, next_code and next_code's shadow *)
Lemma shz_keep3 : forall m m' FBa, agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m' ->
  amem_rng FBa 96 -> apz (S / 2 ^ 3 + 2147450880) 746 (SHF FBa) 12 ->
  shz0 s6a_segs m S dsl_SIZE -> shz0 s6a_segs m' S dsl_SIZE.
Proof.
  intros m m' FBa HAG HAFB HAP HZ.
  apply (shz0_agree s6a_segs _ m m' S dsl_SIZE HAG); [| exact HZ].
  pose proof HAS as HAS'. pose proof HS8 as HS8'.
  assert (HA2 : amem_rng (FBa + 32) 32) by (unfold amem_rng in *; lia).
  pose proof (shadow_rng_apart S dsl_SIZE S dsl_SIZE HAS HAS ltac:(unfold dsl_SIZE; lia)) as D1.
  pose proof (shadow_rng_apart (FBa + 32) 32 S dsl_SIZE HA2 HAS ltac:(unfold dsl_SIZE; lia)) as D2.
  assert (EN : Z.of_nat (nshz S dsl_SIZE) = 746 /\ shadow_of S = S / 2 ^ 3 + 2147450880).
  { pose proof HAS' as X. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X.
    unfold nshz, shadow_of, SHB, dsl_SIZE. rewrite !Z.shiftr_div_pow2 by lia.
    split; [| reflexivity]. clear - HS8' X. rewrite Z2Nat.id; Z.div_mod_to_equations; lia. }
  destruct EN as (EN1 & EN2).
  intros y Hy [H|[H|[H|[]]]].
  - exact (D1 y Hy (or_introl H)).
  - exact (D2 y Hy (or_introl H)).
  - rewrite EN1, EN2 in Hy. cbn [fst snd] in H. unfold apz in HAP. lia.
Qed.

(* a store's side conditions in this phase: the frame and its shadow inside F, apart from the state and the pending
   buffer *)
(*                speed edition 2 (proof only; the BtA_20 recipe): the side goals by their shape. A sub_franges goal
   goes straight to sub_franges_mono (it used to fail four whole-context lias first); a separation disjunction first
   tries only the apz facts that name its other region; the bounds go to lia. Every old closer stays as a fallback. *)
Local Ltac apz_with R :=
  match goal with
  | H : apz _ _ R _ |- _ => let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia]
  | H : apz R _ _ _ |- _ => let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia]
  end.
Local Ltac oth_sep :=
  lazymatch goal with
  | |- _ <= _ \/ _ + _ <= ?R => try unfold dsl_SIZE; apz_with R
  end.
Local Ltac oth_c HFf HFB HFBs :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- sub_franges _ _ _ =>
      first [ eapply sub_franges_mono; [exact HFf | lia | lia]
            | eapply sub_franges_mono; [exact HFB | lia | lia]
            | eapply sub_franges_mono; [exact HFBs | lia | lia] ]
  | |- _ \/ _ => first [ oth_sep | lia | unfold dsl_SIZE in *; lia | bt_apz_lia | unfold dsl_SIZE; bt_apz_lia ]
  | |- _ => first [ lia | unfold dsl_SIZE in *; lia | bt_apz_lia | unfold dsl_SIZE; bt_apz_lia ]
  end.

(* the stores' summary: the state, next_code, next_code's shadow *)
Local Ltac ag3 :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.

(* a cell past this phase's stores, or under its last one *)
Local Ltac cell_c :=
  repeat (first [ apply cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); try assumption.

(* the spills across this phase's stores (the state, next_code, next_code's shadow) *)
Lemma locg_keep_out : forall m m' FBa Fv mc,
  agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m' ->
  apz FBa 96 sa 184 -> amem_rng FBa 96 -> LOCG m Fv FBa mc -> LOCG m' Fv FBa mc.
Proof.
  intros m m' FBa Fv mc HAG Ap3 HAFB HL.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'. pose proof HAF as HAF'.
  unfold BT_FRAME6a, dsl_SIZE in Hsp', HfS, HAF'.
  assert (AW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF | lia | lia]).
  assert (Ho : forall a v, sa <= a -> a + 8 <= sa + 184 -> cell s6a_segs m a 8 v -> cell s6a_segs m' a 8 v).
  { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m m' a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[H|[H|[]]]]; cbn [fst snd] in H; unfold apz, dsl_SIZE in *; lia. }
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

(* the running code after seven levels, in the order the code adds (gcode (pb BC) 7, re-associated) *)
Definition G7 (BC : arr) : Z :=
  (((((((pb BC 0 * 2 ^ 1 + pb BC 1) * 2 ^ 1 + pb BC 2) * 2 ^ 1 + pb BC 3) * 2 ^ 1 + pb BC 4) * 2 ^ 1 + pb BC 5)
     * 2 ^ 1 + pb BC 6) * 2 ^ 1).

(* next_code's first half, +0x1624 .. +0x1744: the shadow cleared, next_code[1..7], bl_count[7]'s shadow checked; the
   running code (next_code[7] before the 16-bit store) in x11 *)
Definition P1REGS (R : bvmap 5 word) (FBa : Z) (BC : arr) : Prop :=
  getr R 11 = zw (G7 BC) /\ getr R 7 = zw (FBa + 32) /\ getr R 6 = zw (SHF FBa)
  /\ getr R 24 = zw (S + 2976) /\ getr R 26 = zw 2147450880 /\ getr R 9 = zw sa /\ getr R 18 = zw T
  /\ getr R 27 = zw FBa.

Definition CH1 : Z := (addr! (AddrA.f_build_tree + 0x1744)).
Definition btCc1 : cfg := CFG FB [] [EVar 1%nat] [CH1] [].
(* EVar 32 S, 33 T, 34 sa, 35 the frame, 36 max_code, 37 the running code *)
Definition VBc0 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 600); (37%nat, 2 ^ 32)].
Definition CRD1 : list (option expr) :=
  [RVal (EAdd (EShr (EVar 35) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EApp1 4 (ELit 0));
   RVal (EAdd (EVar 35) (ELit 32));
   RVal (ELit 0); RVal (EApp1 4 (ELit 1)); RVal (ELit 0); RVal (EApp1 4 (ELit 2)); RVal (ELit 0); RVal (EApp1 4 (ELit 3));
   RVal (ELit 0); RVal (EApp1 4 (ELit 4)); RVal (ELit 0); RVal (EApp1 4 (ELit 5)); RVal (ELit 0); RVal (EApp1 4 (ELit 6));
   RVal (ELit 0)].
Definition CLOBC1 : list reg := [6; 7; 10; 11; 12]%bv.

Lemma c_pro1A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOCG m1 Fv FBa mc ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 ->
  FBF FBa -> FBM m FBa ->
  getr regs 24 = zw (S + 2976) -> getr regs 26 = zw 2147450880 -> getr regs 9 = zw sa -> getr regs 18 = zw T
  -> getr regs 27 = zw FBa ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1624)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x1744)) : word) m' s6a_rom)
    /\ CIN FBa m' m' (U FC DL HP HL HM DP BC OL SL MC) /\ shz0 s6a_segs m' S dsl_SIZE
    /\ PRE9 m' FBa BC 8 /\ NSH m' FBa /\ LOCG m' Fv FBa mc /\ FBM m' FBa
    /\ P1REGS R FBa BC
    /\ agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m'
    /\ (forall r : reg, reg_in r CLOBC1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HLG RBC LBC HFB0 (MFB & MFS)
         P24 P26 P9 P18 P27.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOCG_keep3 m1 m Fv FBa mc HAG0 HLG) as HLGm.
  pose proof HLGm as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  clear HAG0.
  open_ci HC HZ.
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  assert (AP_SSh : apz (S / 2 ^ 3 + 2147450880) 746 (SHF FBa) 12).
  { pose proof HS8 as X1. pose proof H32 as X2. pose proof Ap1 as X3. pose proof BS as X4. pose proof Himg as X5.
    clear - X1 X2 X3 X4 X5. unfold apz in *. destruct X3; [left | right]; Z.div_mod_to_equations; lia. }
  assert (AP_FbW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  assert (AP_FbS : apz (SHF FBa) 12 S 5968)
    by (apply (shadow_apz FBa 96 S 5968 12); [exact HAFB | exact HAS5 | lia | lia]).
  pose proof (RBC 0 ltac:(lia)) as Rb0.
  run btCc1 VBc0 120%nat [false; false; false; false; false; false; false; false]
      CRD1 [(24, EAdd (EVar 32) (ELit 2976)); (26, ELit 2147450880); (9, EVar 34)]
      [S; T; sa; FBa; 0; 0] FC DL HP DP BC.
  all: try vclose.
  assert (AP_FbF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M
        [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther]
        ltac:(oth_c HFf HFB HFBs);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ apply (trees_rod_clearA_wr _ _ HRC);
                                     repeat (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
                                     apply wr_ok_refl
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          assert (AGM : agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m M) by ag3
      end
  end.
  split; [exact (shz_keep3 m _ FBa AGM HAFB AP_SSh HSZ)|].
  split.
  { change 8 with (Z.of_nat 7 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 7) with (Z.of_nat 6 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 6) with (Z.of_nat 5 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 5) with (Z.of_nat 4 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 4) with (Z.of_nat 3 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 3) with (Z.of_nat 2 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 2) with (Z.of_nat 1 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    intros j Hj. lia. }
  split; [unfold NSH; repeat split; cell_c|].
  split; [exact (locg_keep_out m _ FBa Fv mc AGM Ap3 HAFB HLGm)|].
  split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
  split; [unfold P1REGS; bt_regs_of HR Hfr|].
  all: try (unfold G7; bt_nf; reflexivity).
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

Lemma G7_range : forall BC, 0 <= G7 BC < 2 ^ 32.
Proof.
  intros BC. assert (H : forall i, 0 <= pb BC i < 65536) by (intros i; unfold pb; apply Z.mod_pos_bound; lia).
  pose proof (H 0). pose proof (H 1). pose proof (H 2). pose proof (H 3). pose proof (H 4). pose proof (H 5).
  pose proof (H 6). unfold G7. change (2 ^ 1) with 2. lia.
Qed.

(* the state's zero shadow under gen_codes' invariant *)
Lemma shz_keep_cin : forall m1 m FBa X, amem_rng FBa 96 -> CIN FBa m1 m X ->
  shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof.
  intros m1 m FBa X HAFB (_ & _ & HAG & _) HZ.
  apply (shz0_agree s6a_segs _ m1 m S dsl_SIZE HAG); [| exact HZ].
  apply shadow_disj_list; [| exact HAS | unfold dsl_SIZE; lia].
  pose proof HAS as X1. unfold GC.
  repeat (apply Forall_cons; [cbn [fst snd]; unfold amem_rng, dsl_SIZE in *; lia|]). apply Forall_nil.
Qed.

(* the spills across stores to next_code only *)
Lemma locg_keep_nc : forall m m' FBa Fv mc, agree_out [(FBa + 32, 32)] m m' ->
  apz FBa 96 sa 184 -> LOCG m Fv FBa mc -> LOCG m' Fv FBa mc.
Proof.
  intros m m' FBa Fv mc HAG Ap3 HL. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). pose proof HAF as HAF'. unfold BT_FRAME6a in Hsp', HAF'.
  unfold amem_rng, SHB, HIGHMEM_LO in HAF'.
  assert (Ho : forall a v, sa <= a -> a + 8 <= sa + 184 -> cell s6a_segs m a 8 v -> cell s6a_segs m' a 8 v).
  { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m m' a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[]]; cbn [fst snd] in H; unfold apz in *; lia. }
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

(* next_code's second half, +0x1744 .. the loop's head (+0x187c): next_code[8..15], max_code, the loop's set-up *)
Definition CH : Z := (addr! (AddrA.f_build_tree + 0x187c)).
Definition btCc2 : cfg := CFG FB [] [EVar 1%nat] [CH] [].
Definition CLOBC : list reg := [10; 11; 12; 13; 14]%bv.
Definition CRD2 : list (option expr) :=
  [RVal (EApp1 4 (ELit 7));
   RVal (ELit 0); RVal (EApp1 4 (ELit 8)); RVal (ELit 0); RVal (EApp1 4 (ELit 9)); RVal (ELit 0);
   RVal (EApp1 4 (ELit 10)); RVal (ELit 0); RVal (EApp1 4 (ELit 11)); RVal (ELit 0); RVal (EApp1 4 (ELit 12));
   RVal (ELit 0); RVal (EApp1 4 (ELit 13)); RVal (ELit 0); RVal (EApp1 4 (ELit 14)); RVal (EVar 36)].

Lemma c_pro2A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CIN FBa m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  PRE9 m FBa BC 8 -> NSH m FBa -> LOCG m Fv FBa mc ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) -> arr_len BC = 16 -> 0 <= mc < 600 ->
  FBF FBa -> FBM m FBa -> P1REGS regs FBa BC ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x1744)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x187c)) : word) m' s6a_rom)
    /\ CIN FBa m1 m' (U FC DL HP HL HM DP BC OL SL MC)
    /\ NCX m' FBa (NC BC) /\ NSH m' FBa /\ LOCG m' Fv FBa mc /\ FBM m' FBa
    /\ HREGS R FBa mc 0
    /\ (forall r : reg, reg_in r CLOBC = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HPRE HNS HLG RBC LBC Hmc HFB0 (MFB & MFS) HR0.
  pose proof HLG as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104 & D72 & D136 & D112 & D40 & D48 & D80 & D32).
  pose proof (shz_keep_cin m1 m FBa _ (proj1 (proj2 (proj2 HFB0))) HC HZ) as HSZ0.
  destruct HC as (HB & HRC & HAG & MF). unfold mapped, BT_FRAME6a in MF.
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP.
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB)
    as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc).
  clear Hsc Har.
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP.
  assert (AP_SP : apz S 5968 PB PBL) by (unfold apz; lia).
  assert (AP_FS : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia).
  assert (AP_FP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia).
  clear HD HfS HfP.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia).
  assert (HAS5 : amem_rng S 5968) by exact HAS. assert (HAS5' : amem_rng S 5968) by exact HAS.
  assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF.
  assert (HRS5 : rng RNG S 5968) by exact HRS. assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  pose proof HRSd2 as HRSd. pose proof HS8 as HS8'. pose proof Htt as Htt'. pose proof Hsa as Hsa'.
  assert (HSZ : shz0 s6a_segs m S 5968) by exact HSZ0.
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  assert (AP_FbW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  assert (AP_FbF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]).
  pose proof HR0 as (P11 & P7 & P6 & P24 & P26 & P9 & P18 & P27).
  pose proof (G7_range BC) as HG7.
  run btCc2 VBc0 120%nat [false; false; false; false; false; false; false; false]
      CRD2 [(11, EVar 37); (7, EAdd (EVar 35) (ELit 32)); (24, EAdd (EVar 32) (ELit 2976)); (26, ELit 2147450880);
            (9, EVar 34)]
      [S; T; sa; FBa; mc; G7 BC] FC DL HP DP BC.
  all: try vclose.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(oth_c HFf HFB HFBs);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ apply (trees_rod_clearA_wr _ _ HRC);
                                     repeat (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
                                     apply wr_ok_refl
                                   | split; [ unfold GC;
                                              repeat (apply agree_out_wbytes;
                                                      [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                                        | rewrite ?length_Z_to_le_bytes;
                                                          apply sub_franges_later; apply sub_franges_here; cbn; lia ]);
                                              exact HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          assert (AGN : agree_out [(FBa + 32, 32)] m M)
            by (repeat (apply agree_out_wbytes;
                        [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                          | rewrite ?length_Z_to_le_bytes; apply sub_franges_here; cbn; lia ]);
                apply agree_out_refl)
      end
  end.
  split.
  { intros i Hi. apply (fun H : PRE9 _ FBa BC 16 => H i ltac:(lia)).
    change 16 with (Z.of_nat 15 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 15) with (Z.of_nat 14 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 14) with (Z.of_nat 13 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 13) with (Z.of_nat 12 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 12) with (Z.of_nat 11 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 11) with (Z.of_nat 10 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 10) with (Z.of_nat 9 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 9) with (Z.of_nat 8 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    exact HPRE. }
  split; [unfold NSH in *; destruct HNS as (N4 & N5 & N6 & N7); repeat split; cell_c|].
  split; [exact (locg_keep_nc m _ FBa Fv mc AGN Ap3 HLG)|].
  split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
  split; [cregs HR Hfr|].
  all: try (f_equal; rewrite ?Z.mod_small by lia; lia).
  bt_fr_weak Hfr.
Qed.

End Walk.
End FXG.
