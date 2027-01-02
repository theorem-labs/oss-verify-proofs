(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TfA_5 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/TFB6_3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TfA_4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CompressBlk6u_1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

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
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; symex_read_auto
            | sh_rd
            | sh_sep
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symmetry; apply zw_u
            | intros; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

 
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (22, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880);
   (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 5912)); (23, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2047)); (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2750));
   (2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

 
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.

Local Abbreviation DR := (TfA_4.DR p).
Local Abbreviation LR := (TfA_4.LR S).
Local Abbreviation blk_initA := (TfA_4.blk_initA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation blk_skipA := (TfA_4.blk_skipA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation blk_zeroA := (TfA_4.blk_zeroA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation blk_nzA := (TfA_4.blk_nzA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

 
Definition blk23 (X : deflate_state) : bool :=
  negb (arr_get (ds_dyn_ltree_fc X) 0 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 1 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 2 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 3 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 4 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 5 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 6 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 14 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 15 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 16 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 17 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 18 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 19 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 20 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 21 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 22 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 23 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 24 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 25 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 28 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 29 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 30 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 31 =? 0).

 
Definition ST (regs : bvmap 5 word) (m : word -> option byte) (R : bvmap 5 word) (n mv : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0xe4)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x110)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
  /\ KR R /\ DR R /\ LR R n mv
  /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_4.BLCLOB = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
 
Definition FIN (regs : bvmap 5 word) (m : word -> option byte) (pc : word) (wl : bool) : Prop :=
  exists R,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0xe4)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R pc m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ KR R /\ DR R
    /\ (wl = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 212) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (S + 212) (-1)))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_4.BLCLOB = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).

Lemma st_skip : forall regs m1 m X R n mv,
  FI m1 m X -> 0 <= bufp < 2 ^ 64 -> ST regs m R n mv -> 0 <= n < 31 -> 0 <= mv < 2 ^ 32 -> mv mod 2 = 0 ->
  exists R', ST regs m R' (n + 1) (mv / 2).
Proof using HH.
  intros regs m1 m X R n mv HF Hbufp (H0 & K0 & D0 & L0 & F0) Hn Hmv Hbit.
  destruct (blk_skipA R m1 m X n mv HF K0 D0 L0 ltac:(lia) Hmv Hbufp Hbit) as (R' & H1 & K1 & D1 & L1 & F1).
  unfold TfA_4.LNEXT in H1. replace (n + 1 =? 32) with false in H1 by (symmetry; apply Z.eqb_neq; lia).
  exists R'. split; [exact (mstepsF_trans _ _ _ _ _ H0 H1)|]. split; [exact K1|]. split; [exact D1|].
  split; [exact L1|]. intros r Hr. rewrite (F1 r Hr). exact (F0 r Hr).
Qed.

Lemma st_zero : forall regs m1 m X R n mv,
  FI m1 m X -> 0 <= bufp < 2 ^ 64 -> ST regs m R n mv -> 0 <= n < 31 -> 0 <= mv < 2 ^ 32 -> mv mod 2 = 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_fc X) n = 0 ->
  exists R', ST regs m R' (n + 1) (mv / 2).
Proof using HH.
  intros regs m1 m X R n mv HF Hbufp (H0 & K0 & D0 & L0 & F0) Hn Hmv Hbit Hz.
  destruct (blk_zeroA R m1 m X n mv HF K0 D0 L0 ltac:(lia) Hmv Hbufp Hbit Hz) as (R' & H1 & K1 & D1 & L1 & F1).
  unfold TfA_4.LNEXT in H1. replace (n + 1 =? 32) with false in H1 by (symmetry; apply Z.eqb_neq; lia).
  exists R'. split; [exact (mstepsF_trans _ _ _ _ _ H0 H1)|]. split; [exact K1|]. split; [exact D1|].
  split; [exact L1|]. intros r Hr. rewrite (F1 r Hr). exact (F0 r Hr).
Qed.

Lemma st_nz : forall regs m1 m X R n mv,
  FI m1 m X -> 0 <= bufp < 2 ^ 64 -> ST regs m R n mv -> 0 <= n < 32 -> 0 <= mv < 2 ^ 32 -> mv mod 2 = 1 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_fc X) n < 65536 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_fc X) n <> 0 ->
  FIN regs m ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x1ec)) : word) false.
Proof using HH.
  intros regs m1 m X R n mv HF Hbufp (H0 & K0 & D0 & L0 & F0) Hn Hmv Hbit Hty Hnz.
  destruct (blk_nzA R m1 m X n mv HF K0 D0 L0 Hn Hmv Hbufp Hbit Hty Hnz) as (R' & H1 & K1 & D1 & F1).
  exists R'. split; [exact (mstepsF_trans _ _ _ _ _ H0 H1)|]. split; [exact K1|]. split; [exact D1|].
  split; [intros Hc; discriminate Hc|].
  intros r Hr. rewrite (F1 r Hr). exact (F0 r Hr).
Qed.

Lemma st_last_zero : forall regs m1 m X R mv,
  FI m1 m X -> 0 <= bufp < 2 ^ 64 -> ST regs m R 31 mv -> 0 <= mv < 2 ^ 32 -> mv mod 2 = 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_fc X) 31 = 0 ->
  FIN regs m ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x160)) : word) true.
Proof using HH.
  intros regs m1 m X R mv HF Hbufp (H0 & K0 & D0 & L0 & F0) Hmv Hbit Hz.
  destruct (blk_zeroA R m1 m X 31 mv HF K0 D0 L0 ltac:(lia) Hmv Hbufp Hbit Hz) as (R' & H1 & K1 & D1 & L1 & F1).
  destruct L1 as (_ & _ & L14 & L13 & _).
  exists R'. split; [exact (mstepsF_trans _ _ _ _ _ H0 H1)|]. split; [exact K1|]. split; [exact D1|].
  split; [intros _; split; [exact L14 | exact L13]|].
  intros r Hr. rewrite (F1 r Hr). exact (F0 r Hr).
Qed.

 
Local Ltac snorm SS :=
  lazymatch type of SS with
  | ST ?rg ?mm ?R ?n ?mv =>
      let n' := eval vm_compute in n in let mv' := eval vm_compute in mv in
      change (ST rg mm R n' mv') in SS
  end.
 
Local Ltac sclr HF Hbufp SS :=
  lazymatch type of SS with
  | ST ?rg ?mm ?R ?n ?mv =>
      let R' := fresh "R" in let S' := fresh "S" in
      destruct (st_skip rg _ mm _ R n mv HF Hbufp SS ltac:(lia) ltac:(lia) eq_refl) as (R' & S');
      clear SS; rename S' into SS; snorm SS
  end.
 
Local Ltac sset X HF Hbufp Hty SS :=
  lazymatch type of SS with
  | ST ?rg ?mm ?R ?n ?mv =>
      let E := fresh "E" in
      destruct (arr_get (ds_dyn_ltree_fc X) n =? 0) eqn:E; cbn [negb orb];
      [ let R' := fresh "R" in let S' := fresh "S" in
        destruct (st_zero rg _ mm _ R n mv HF Hbufp SS ltac:(lia) ltac:(lia) eq_refl (proj1 (Z.eqb_eq _ _) E))
          as (R' & S');
        clear SS; rename S' into SS; snorm SS
      | exact (st_nz rg _ mm _ R n mv HF Hbufp SS ltac:(lia) ltac:(lia) eq_refl (Hty n ltac:(lia))
                 (proj1 (Z.eqb_neq _ _) E)) ]
  end.



Lemma probesA : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_dyn_ltree_fc X) n < 65536) ->
  exists R,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0xe4)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if blk23 X then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x1ec)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_block + 0x160)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ KR R /\ DR R
    /\ (blk23 X = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 212) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (S + 212) (-1)))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TfA_4.BLCLOB = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HH.
  intros regs m1 m X HF HK HD Hbufp Hty.
  assert (G : FIN regs m (if blk23 X then ((waddr! (AddrAUS.f__tr_flush_block + 0x1ec)) : word)
                          else ((waddr! (AddrAUS.f__tr_flush_block + 0x160)) : word)) (negb (blk23 X))).
  2:{ destruct G as (R & G0 & GK & GD & GW & GF). exists R. split; [exact G0|]. split; [exact GK|]. split; [exact GD|].
      split; [intros EB; apply GW; rewrite EB; reflexivity | exact GF]. }
  unfold blk23.
  destruct (blk_initA regs m1 m X HF HK HD Hbufp) as (R0 & H0 & K0 & D0 & L0 & F0).
  assert (SS : ST regs m R0 0 TfA_4.BMASK)
    by (split; [exact H0|]; split; [exact K0|]; split; [exact D0|]; split; [exact L0 | exact F0]).
  clear H0 K0 D0 L0 F0. unfold TfA_4.BMASK in SS.
   
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
   
  sclr HF Hbufp SS. sclr HF Hbufp SS. sclr HF Hbufp SS. sclr HF Hbufp SS. sclr HF Hbufp SS. sclr HF Hbufp SS.
  sclr HF Hbufp SS.
   
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
   
  sclr HF Hbufp SS. sclr HF Hbufp SS.
   
  sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS. sset X HF Hbufp Hty SS.
   
  lazymatch type of SS with
  | ST ?rg ?mm ?R ?n ?mv =>
      let E := fresh "E" in
      destruct (arr_get (ds_dyn_ltree_fc X) 31 =? 0) eqn:E; cbn [negb orb];
      [ exact (st_last_zero rg _ mm _ R mv HF Hbufp SS ltac:(lia) eq_refl (proj1 (Z.eqb_eq _ _) E))
      | exact (st_nz rg _ mm _ R 31 mv HF Hbufp SS ltac:(lia) ltac:(lia) eq_refl (Hty 31 ltac:(lia))
                 (proj1 (Z.eqb_neq _ _) E)) ]
  end.
Qed.

End Walk.
End FXG.
