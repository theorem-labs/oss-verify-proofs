(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ReadBufK6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWin6aAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWinF6aCE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FillWinF6aKE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma rdn1_mappedR : forall m (a : Z) b, m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) <> None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) 1 = Some [b] -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = Some b.
Proof using .
  intros m a b Hm H. destruct (m (zw a)) as [b0|] eqn:E; [|contradiction].
  cbn [rdn] in H. rewrite E in H. cbn in H. injection H as <-. reflexivity.
Qed.
Lemma rdn_pt_eqR : forall m1 m2 (a : Z) n bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) n = Some bs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) n = Some bs ->
  0 <= a -> a + Z.of_nat n < 2 ^ 64 ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> m1 x <> None /\ m2 x <> None) ->
  forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> m2 x = m1 x.
Proof using .
  intros m1 m2 a n bs H1 H2 Ha Hn Hmap x Hx.
  pose proof (rdn_length _ _ _ _ _ H1) as L.
  set (k := Z.to_nat (bv_unsigned x - a)).
  assert (Hk : (k + 1 <= n)%nat) by (subst k; lia).
  pose proof (rdn_sub s6a_segs k n (zw a) m1 bs 1 H1 Hk) as K1.
  pose proof (rdn_sub s6a_segs k n (zw a) m2 bs 1 H2 Hk) as K2.
  rewrite <- zw_add_nat in K1, K2.
  replace (a + Z.of_nat k) with (bv_unsigned x) in K1, K2 by (subst k; lia).
  assert (Ex : zw (bv_unsigned x) = x).
  { apply bv_eq. pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in XR. rewrite u_zw_small by lia. reflexivity. }
  destruct (Hmap x Hx) as (M1 & M2). rewrite <- Ex in M1, M2.
  destruct (skipn k bs) as [|b rest] eqn:E.
  - exfalso. pose proof (f_equal (@length byte) E) as LE. rewrite length_skipn in LE. cbn [length] in LE. lia.
  - cbn [firstn] in K1, K2.
    pose proof (rdn1_mappedR m1 (bv_unsigned x) b M1 K1) as B1.
    pose proof (rdn1_mappedR m2 (bv_unsigned x) b M2 K2) as B2.
    rewrite Ex in B1, B2. rewrite B1, B2. reflexivity.
Qed.
Lemma rdn_mapped_exR : forall n m a, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> m x <> None) ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (Z_to_bv 64 a) n = Some bs /\ length bs = n.
Proof using .
  induction n as [|n IH]; intros m a Ha Hn Hm; [exists []; split; reflexivity|].
  cbn [rdn]. destruct (m (Z_to_bv 64 a)) as [b|] eqn:Eb.
  2:{ exfalso. apply (Hm (Z_to_bv 64 a)); [| exact Eb]. change (Z_to_bv 64 a) with (zw a). rewrite u_zw_small by lia. lia. }
  destruct (IH m (a + 1) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply Hm; lia)) as (bs & E & L).
  replace (Z_to_bv 64 a + 1)%bv with (Z_to_bv 64 (a + 1)).
  2:{ change (Z_to_bv 64 (a + 1)) with (zw (a + Z.of_nat 1)). rewrite zw_add_nat. reflexivity. }
  rewrite E. exists (b :: bs). split; [reflexivity | cbn; lia].
Qed.
Lemma in_franges_exR : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges L x -> exists a n, In (a, n) L /\ a <= x < a + n.
Proof using .
  induction L as [|[a n] L IH]; cbn [in_franges]; intros x H; [destruct H|].
  destruct H as [H|H]; [exists a, n; split; [left; reflexivity | exact H]|].
  destruct (IH x H) as (a' & n' & Hi & Hx). exists a', n'. split; [right; exact Hi | exact Hx].
Qed.
Lemma in_franges_decR : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges L x \/ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges L x.
Proof using .
  induction L as [|[a n] L IH]; cbn [in_franges]; intros x; [right; tauto|].
  destruct (IH x) as [H|H]; [left; right; exact H|].
  destruct (Z_le_gt_dec a x), (Z_lt_ge_dec x (a + n));
    [left; left; lia | | |]; right; intros [Hc|Hc]; first [lia | exact (H Hc)].
Qed.
Lemma in_franges_appR : forall (L F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (L ++ F) x <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges L x \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F x.
Proof using .
  induction L as [|[a n] L IH]; intros F x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.
Lemma agree_fillR : forall (L F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) m m1 m2,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (L ++ F) m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (L ++ F) m m2 ->
  (forall a n, In (a, n) L ->
     (exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z.to_nat n) = Some bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) (Z.to_nat n) = Some bs)
     /\ 0 <= a /\ 0 <= n /\ a + n < 2 ^ 64
     /\ (forall x : word, a <= bv_unsigned x < a + n -> m1 x <> None /\ m2 x <> None)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F m1 m2.
Proof using .
  intros L F m m1 m2 H1 H2 HL x Hx.
  destruct (in_franges_decR L (bv_unsigned x)) as [HinL|HnL].
  - destruct (in_franges_exR L _ HinL) as (a & n & Hi & Hax).
    destruct (HL a n Hi) as ((bs & R1 & R2) & Ha & Hn0 & Hn & Hmap).
    apply (rdn_pt_eqR m1 m2 a (Z.to_nat n) bs R1 R2 Ha ltac:(lia)); [|lia].
    intros y Hy. apply Hmap. lia.
  - assert (Ho : ~ in_franges (L ++ F) (bv_unsigned x)) by (rewrite in_franges_appR; tauto).
    rewrite (H2 x Ho), (H1 x Ho). reflexivity.
Qed.
Lemma amem_rng_subR : forall a n a' n', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= a' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a' n'.
Proof using . unfold amem_rng. lia. Qed.
Lemma rb_ck_tabs_of_imgshR : forall RNG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CkStmtF6a.ck_tabs_rngF RNG.
Proof using .
  intros RNG H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.
Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMemE.fw_preE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWinF6aKE.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FWAM S p zp ds sp.
Hypothesis HINP : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_in zp \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds)) = 0.
Hypothesis HUBT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrApi6a.UBT S p.
Hypothesis RBUF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufB6a.read_buf_run6aF.
Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.CSTL ds).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LREGSP S sp).
Local Abbreviation RBCREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWinF6aCE.RBCREGS S sp).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updW := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Ltac unf_stk :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Local Ltac unf_stk_all :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.FW_FRAME, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *.
Local Ltac open_fw := open_fwpreE HFW; unf_stk_all.
Local Ltac apart i j := apart_ofE HFW i j.
Local Ltac sub_lf := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FillWin6aAE.LF; unf_stk; repeat first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges_later ].
Lemma win_tight : forall mw m' (usp N : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out usp N) mw m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mw usp N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' usp N ->
  sp - 4464 <= usp - N -> usp <= sp - 288 -> 0 < N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m'.
Proof using HAM HD2 HFW PV2.
  intros mw m' usp N Hag HZ0 HZ1 H1 H2 HN. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  eapply agree_out_weaken; [apply (DeflKitA6aE.stk_out_tighten _ _ usp N Hag HZ0 HZ1); lia|].
  intros x [Hx|[]]. cbn [in_franges]. left. lia.
Qed.
Lemma grows_win : forall m mw m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m' -> (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - 4464) 4176 ->
  forall x, mw x <> None -> m' x <> None.
Proof using .
  intros m mw m' Hag Hgr MF x Hx. unfold mapped in MF.
  destruct (Z_lt_dec (bv_unsigned x) (sp - 4464)) as [L|L];
    [| destruct (Z_lt_dec (bv_unsigned x) (sp - 288)) as [L2|L2]].
  - rewrite (Hag x) by (cbn; lia). exact Hx.
  - apply Hgr. apply MF. lia.
  - rewrite (Hag x) by (cbn; lia). exact Hx.
Qed.
Lemma RI_callee : forall mw m' s',
  RI mw s' -> CSTL s' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m' ->
  (forall x, mw x <> None -> m' x <> None) ->
  RI m' s'.
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros mw m' s' HRI HK Hag' Hgw.
  apply (RI_below mw m' s' HRI HK);
    [unf_stk; replace (288 + (80 + 4096) - 288) with 4176 by lia;
     replace (sp - (288 + (80 + 4096))) with (sp - 4464) by lia; exact Hag'
    | exact Hgw].
Qed.
End Walk.
End FXG.
