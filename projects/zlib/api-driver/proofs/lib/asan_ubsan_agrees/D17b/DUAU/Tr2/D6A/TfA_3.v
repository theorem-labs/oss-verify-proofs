(* the both image, A RE-WALK of the prologue (dirs [true; true; false; false / true], the same four reads):
   a 128-byte frame with the 13 saves at SP + 120 .. SP + 24; the state pointer's alignment and null tests at the
   entry; other registers at the two cut points (KR: s0 = S, s1 = last, s4 = stored_len, s5 = buf, s6 = the shadow
   base, s2 = &opt_len, s7 = S + 2047, s3 = S + 2750 = &bl_tree[0].Len where ASan held S + 2506); the cut points
   f + 0x98 (level > 0) and f + 0x154; PRCLOB = the registers this prologue writes. No premise is added: the
   alignment and null tests are closed by the record's UBT (its fields ubt_S8 and ubt_S1). The other comments are
   the ASan text's. *)
(*         (trees.c): _tr_flush_block on the dsl ASan image, part 3: the prologue, entry .. +0x80:
   the 112-byte frame with its 13 saved registers, the shadow base from the image (A_SHGOT / A_SHVAR), s->level behind
   its shadow check, and the branch on level > 0 (+0x84, the trees) or not (+0x440, the stored / static sizes). Its
   memory is the walk's m1 (FI m1 m1 ds). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= bt_read_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

(* the walk's registers: S, last, stored_len, buf, the shadow base, &opt_len, S + 2047, S + 2506, the frame *)
Definition KR (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bufp
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2047)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2750) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP.

(* the saved registers *)
Definition SAVt (m : word -> option byte) (regs : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + 120) 8 (bv_unsigned (getr regs 1)) /\ cell s6a_segs m (SP + 112) 8 (bv_unsigned (getr regs 8))
  /\ cell s6a_segs m (SP + 104) 8 (bv_unsigned (getr regs 9)) /\ cell s6a_segs m (SP + 96) 8 (bv_unsigned (getr regs 18))
  /\ cell s6a_segs m (SP + 88) 8 (bv_unsigned (getr regs 19)) /\ cell s6a_segs m (SP + 80) 8 (bv_unsigned (getr regs 20))
  /\ cell s6a_segs m (SP + 72) 8 (bv_unsigned (getr regs 21)) /\ cell s6a_segs m (SP + 64) 8 (bv_unsigned (getr regs 22))
  /\ cell s6a_segs m (SP + 56) 8 (bv_unsigned (getr regs 23)) /\ cell s6a_segs m (SP + 48) 8 (bv_unsigned (getr regs 24))
  /\ cell s6a_segs m (SP + 40) 8 (bv_unsigned (getr regs 25)) /\ cell s6a_segs m (SP + 32) 8 (bv_unsigned (getr regs 26))
  /\ cell s6a_segs m (SP + 24) 8 (bv_unsigned (getr regs 27)).

Lemma SAVt_fi : forall m1 m X regs, FI m1 m X -> SAVt m1 regs -> SAVt m regs.
Proof using HH.
  intros m1 m X regs HF (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13).
  pose proof (TfA_1.fi_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m X) as K.
  unfold SAVt. repeat split; (eapply K; [exact HF | eassumption | lia | cbn; lia]).
Qed.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ symmetry; apply zw_u
            | intros; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | eexists; split; [eassumption | rewrite bytes_le_Z_to_le by lia; reflexivity]
            | symexF_acc ].

(* the 11-15 per-conjunct SAVt tactic of the walk's closer, as its own Ltac (one conjunct per sentence there) *)
Local Ltac sav_cell :=
  repeat (first [ apply BtA_1.cell_write_same_eqmA; [lia | lia | cbn; lia | reflexivity]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]).

Definition prC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrAU.f__tr_flush_block + 0x98)); (addr! (AddrAU.f__tr_flush_block + 0x154))] [].
(* EVar 32 S, 33 buf, 34 stored_len, 35 last, 36 sp, 37 .. 49 the saved registers (x1, x8, x9, x18 .. x27),
   50 s->level *)
Definition prVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 32); (35%nat, 2); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
   (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 31)].
Definition prP : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 33); (12, EVar 34); (13, EVar 35); (2, EVar 36); (1, EVar 37); (8, EVar 38);
   (9, EVar 39); (18, EVar 40); (19, EVar 41); (20, EVar 42); (21, EVar 43); (22, EVar 44); (23, EVar 45);
   (24, EVar 46); (25, EVar 47); (26, EVar 48); (27, EVar 49)].

Local Ltac run fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in prVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs prC fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF ds) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
  | |- _ => side_closer
  end.
Definition PRCLOB : list reg := [2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23]%bv.

Lemma pro_A : forall regs,
  0 <= ds_level ds < 2 ^ 31 -> 0 <= bufp < 2 ^ 64 ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_block) : word) mem s6a_rom)
            (mkst R (if 0 <? ds_level ds then ((waddr! (AddrAU.f__tr_flush_block + 0x98)) : word)
                     else ((waddr! (AddrAU.f__tr_flush_block + 0x154)) : word)) m1 s6a_rom)
    /\ FI m1 m1 ds /\ SAVt m1 regs /\ KR R
    /\ (forall r : reg, reg_in r PRCLOB = false -> getr R r = getr regs r).
Proof using HLb Hcf.
  intros regs Hlev Hbufp P10 P11 P12 P13 P2 P1.
  pose proof (tfa_br HH) as HB. pose proof (tfa_shzS HH) as HSZ. unfold dsl_SIZE in HSZ.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (SH1 & SH2).
  pose proof HLb as (HS' & HPB' & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (dsl_level _ _ _ _ _ _ _ _ Hsc) as C196. clear Hsc.
  pose proof Hcf as (Hsp0 & HFf & Hmf & HfS & HfP). unfold TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in Hsp0, HFf, Hmf, HfS, HfP.
  pose proof Hmf as MF. unfold mapped in MF. unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH1.
  pose proof (tfa_rI HH) as HRI. pose proof (tfa_rF HH) as HRF. unfold TFB_FRAME6a, BT_FRAME6a in HRF.
  pose proof (tfa_rS HH) as HRS. unfold dsl_SIZE in HRS.
  pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8.
  (* the both image: the entry tests the state pointer's 8-alignment (`and a0,a0,7`, (listing line)) and that it
     is not null ((listing line)) before anything else *)
  assert (HSl : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  pose proof (ubt_S1 _ _ (tfa_ub HH)) as HS1.
  assert (HSnz : S <> 0) by lia.
  pose proof (tfa_amS HH) as HAS. pose proof (tfa_amS HH) as HASu. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HASu.
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1)).
  { apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]. }
  destruct (tfa_rt HH) as (HSB & _).
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  (* the GOT slot and the shadow-base variable through AddrA's names (only-parsing literals), so S17's table moves them *)
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8
                = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8
                = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (u64_range (getr regs 1)). pose proof (u64_range (getr regs 8)). pose proof (u64_range (getr regs 9)).
  pose proof (u64_range (getr regs 18)). pose proof (u64_range (getr regs 19)). pose proof (u64_range (getr regs 20)).
  pose proof (u64_range (getr regs 21)). pose proof (u64_range (getr regs 22)). pose proof (u64_range (getr regs 23)).
  pose proof (u64_range (getr regs 24)). pose proof (u64_range (getr regs 25)). pose proof (u64_range (getr regs 26)).
  pose proof (u64_range (getr regs 27)).
  (* everything but the run: the frame's stores give FI m1 m1 ds and SAVt *)
  assert (FIN : forall R M (pc : word),
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_block) : word) mem s6a_rom) (mkst R pc M s6a_rom) ->
    agree_out [(SP, 128)] mem M -> SAVt M regs -> KR R ->
    (forall r : reg, reg_in r PRCLOB = false -> getr R r = getr regs r) ->
    exists R' m1,
      mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_block) : word) mem s6a_rom) (mkst R' pc m1 s6a_rom)
      /\ FI m1 m1 ds /\ SAVt m1 regs /\ KR R'
      /\ (forall r : reg, reg_in r PRCLOB = false -> getr R' r = getr regs r)).
  { intros R M pc Hms AGM HSV HK Hfr. exists R, M. split; [exact Hms|].
    pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
    assert (SUB : forall x, in_franges [(SP, 128)] x -> in_franges F x).
    { intros x [Hx|[]]. apply HFf. lia. }
    assert (HB1 : BR6a F mem0 S p PBL M ds).
    { apply (BR_agree_far F mem0 S p PBL mem M ds [(SP, 128)] HLb HB AGM SUB); [| | exact HG];
        intros x Hx [Hi|[]]; unfold dsl_SIZE in *; lia. }
    assert (HRC1 : trees_rod_clearA M).
    { apply (trees_rod_clearA_agree _ mem M (tfa_rod HH) AGM). intros x [Hx|[]]. apply MF. lia. }
    split.
    { apply (TfA_1.fi_init F mem0 mem S p PBL sp L LB M ds HB1 HRC1); [| exact AGM | exact HG].
      unfold TFB_FRAME6a, BT_FRAME6a. intros x Hx. apply HG. apply MF. lia. }
    split; [exact HSV|]. split; [exact HK | exact Hfr]. }
  destruct (Z.ltb_spec 0 (ds_level ds)) as [CL|CL].
  2: run 40%nat [true; true; false; true] [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 50)] prP [S; bufp; len; last; sp; bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27); ds_level ds].
     all: run_post.
  1: run 40%nat [true; true; false; false] [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 50)] prP [S; bufp; len; last; sp; bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27); ds_level ds].
     all: run_post.
  all: lazymatch goal with
       | H : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => apply (FIN R M _ H)
       end.
  (* the 11-15 closer sentence, one sentence per goal kind (same tactic per goal); the two SAVt goals one conjunct
     per sentence (13 each) *)
  all: lazymatch goal with
       | |- agree_out _ _ _ =>
           repeat (apply agree_out_wbytes;
                   [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                     | rewrite ?length_Z_to_le_bytes; apply sub_franges_here; cbn; lia ]);
           apply agree_out_refl
       | |- _ => idtac
       end.
  all: lazymatch goal with
       | |- KR _ => unfold KR; bt_regs_of HR Hfr
       | |- _ => idtac
       end.
  all: lazymatch goal with
       | |- forall r, _ => bt_fr_weak Hfr
       | |- _ => idtac
       end.
  all: lazymatch goal with
       | |- SAVt _ _ => unfold SAVt; repeat split
       end.
  1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell.
  1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell.
  1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell.
  1: sav_cell. 1: sav_cell. 1: sav_cell. 1: sav_cell.
Qed.

End Walk.
End FXG.
