From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufK6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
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
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma rdn1_mappedR : forall m (a : Z) b, m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 1 = Some [b] -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) = Some b.
Proof using .
  intros m a b Hm H. destruct (m (zw a)) as [b0|] eqn:E; [|contradiction].
  cbn [rdn] in H. rewrite E in H. cbn in H. injection H as <-. reflexivity.
Qed.

Lemma rdn_pt_eqR : forall m1 m2 (a : Z) n bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some bs ->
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
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (Z_to_bv 64 a) n = Some bs /\ length bs = n.
Proof using .
  induction n as [|n IH]; intros m a Ha Hn Hm; [exists []; split; reflexivity|].
  cbn [rdn]. destruct (m (Z_to_bv 64 a)) as [b|] eqn:Eb.
  2:{ exfalso. apply (Hm (Z_to_bv 64 a)); [| exact Eb]. change (Z_to_bv 64 a) with (zw a). rewrite u_zw_small by lia. lia. }
  destruct (IH m (a + 1) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply Hm; lia)) as (bs & E & L).
  replace (Z_to_bv 64 a + 1)%bv with (Z_to_bv 64 (a + 1)).
  2:{ change (Z_to_bv 64 (a + 1)) with (zw (a + Z.of_nat 1)). rewrite zw_add_nat. reflexivity. }
  rewrite E. exists (b :: bs). split; [reflexivity | cbn; lia].
Qed.

Lemma in_franges_exR : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges L x -> exists a n, In (a, n) L /\ a <= x < a + n.
Proof using .
  induction L as [|[a n] L IH]; cbn [in_franges]; intros x H; [destruct H|].
  destruct H as [H|H]; [exists a, n; split; [left; reflexivity | exact H]|].
  destruct (IH x H) as (a' & n' & Hi & Hx). exists a', n'. split; [right; exact Hi | exact Hx].
Qed.

Lemma in_franges_decR : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges L x \/ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges L x.
Proof using .
  induction L as [|[a n] L IH]; cbn [in_franges]; intros x; [right; tauto|].
  destruct (IH x) as [H|H]; [left; right; exact H|].
  destruct (Z_le_gt_dec a x), (Z_lt_ge_dec x (a + n));
    [left; left; lia | | |]; right; intros [Hc|Hc]; first [lia | exact (H Hc)].
Qed.

Lemma in_franges_appR : forall (L F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (L ++ F) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges L x \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x.
Proof using .
  induction L as [|[a n] L IH]; intros F x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

Lemma agree_fillR : forall (L F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) m m1 m2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (L ++ F) m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (L ++ F) m m2 ->
  (forall a n, In (a, n) L ->
     (exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z.to_nat n) = Some bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z.to_nat n) = Some bs)
     /\ 0 <= a /\ 0 <= n /\ a + n < 2 ^ 64
     /\ (forall x : word, a <= bv_unsigned x < a + n -> m1 x <> None /\ m2 x <> None)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m1 m2.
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

Lemma amem_rng_subR : forall a n a' n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= a' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a' n'.
Proof using . unfold amem_rng. lia. Qed.

Lemma rb_ck_tabs_of_imgshR : forall RNG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of AddrAU.img_lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF RNG.
Proof using .
  intros RNG H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis HINP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) = 0.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation RBCREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.RBCREGS S sp).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updW := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac unf_stk :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Ltac unf_stk_all :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
Local Ltac open_fw := open_fwpre HFW; unf_stk_all.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac sub_lf := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF; unf_stk; repeat first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later ].

Local Ltac open_rbs HRI HW HK :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let KIL := fresh "KIL" in pose proof (f_equal (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len Z) Kin) as KIL; cbn beta in KIL;
  let AMB := fresh "AMB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & AMI & AMK1 & AMK2);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AMK1; unf_stk; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK in AMK1, AMK2;
  pose proof HUB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HRI as (Hz & _ & _ & MF & MS & MW & _ & _ & MZ & _ & _ & HRM);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MF, MS, MW, MZ; unf_stk; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in MF, MS, MW, MZ;
  pose proof (proj2 ROM_local _ HRM) as HMI;
  pose proof (SHW_RI _ _ HRI) as (RTC & TB & SSS & SSW & _ & _ & SSZ & SIN & SSK & WW & WIN);
  unf_stk; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSK, SSS, SSZ;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.fwf_facts _ _ _ _ _ _ _ HFW HF)
    as (FI & FIS & FK & FS & FW & _ & _ & FZ & FN & FSw & FWw & _ & _ & FZw & FNw & FSd & FWd & _ & _ & FZd);
  unf_stk_all.

Local Ltac ap2 i j := apart i j; unf_stk; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *; lia.
Local Ltac off_img a n :=
  let H1 := fresh "Hoi" in let H2 := fresh "Hoi" in
  destruct (Z_le_gt_dec (a + n) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO) as [H1|H1];
  [left; first [ exact H1 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ]|];
  destruct (Z_le_gt_dec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI a) as [H2|H2];
  [right; first [ exact H2 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ]|];
  exfalso; apply (HLFimg (Z.max a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO));
  [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF; unf_stk; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges];
    (first [ (clear - H1 H2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *; lia) | (keep_arith; lia) | lia ])
  | first [ (clear - H1 H2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia)
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ] ].

Local Ltac off_img2 a n h1 h2 h3 h4 h5 :=
  let H1 := fresh "Hoi" in let H2 := fresh "Hoi" in
  destruct (Z_le_gt_dec (a + n) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO) as [H1|H1];
  [left; first [ exact H1 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ]|];
  destruct (Z_le_gt_dec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI a) as [H2|H2];
  [right; first [ exact H2 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ]|];
  exfalso; apply (HLFimg (Z.max a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO));
  [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF; unf_stk; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges];
    (first [ (do 6 right; left; keep_arith; lia) | (keep_arith; lia) | lia ])
  | first [ (clear - H1 H2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia)
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in *; lia ] ].

Local Abbreviation rblen := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a.

Lemma rb_postA : forall regs m s more,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> RBCREGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw more ->
  0 <= more <= 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) ->
  let len := rblen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) more in
  let d := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) (Z.to_nat len) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ (len = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (sp - 288) 4176) m m')
    /\ (0 < len ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s))) (length d) = Some d
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' strm 8 (INP + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (strm + 8) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) - len)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (strm + 16) 8 ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len) mod 2 ^ 64)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (strm + 96) 8
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_adler6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) mod 2 ^ 64) (W + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) d)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((W + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s), len) :: (strm, 12) :: (strm + 16, 8)
                          :: (strm + 96, 8) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (sp - 288) 4176) m m')
    /\ (forall x, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (sp - 288) 4176.
Proof using HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s more HRI HW HK HQ H10 H11 H12 Hm Hai len d. open_rbs HRI HW HK.
  pose proof Hz as (Hsc & Hwin & _ & _ & Zs & Hin).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold zsl_input in Hin.
  pose proof (zsl_next_in _ _ _ _ _ _ Zs) as Z0. rewrite Z.add_0_r in Z0.
  pose proof (zsl_avail_in _ _ _ _ _ _ Zs) as Z8. pose proof (zsl_total_in _ _ _ _ _ _ Zs) as Z16.
  pose proof (zsl_state _ _ _ _ _ _ Zs) as Z56. pose proof (zsl_adler _ _ _ _ _ _ Zs) as Z96.
  pose proof (dsl_wrap _ _ _ _ _ _ _ _ Hsc) as C48.
  assert (Z96m : cell s6a_segs m (strm + 96) 8 (cs_adler (ds_strm s) mod 2 ^ 64)).
  { unfold cell in Z96 |- *. rewrite Z_to_le_bytes_mod64 by lia. exact Z96. }
  assert (Hlen : 0 <= len <= cs_avail_in (ds_strm s) /\ len <= more)
    by (subst len; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a;
        destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) more); lia).
  assert (IL0 : 0 < ILEN) by lia.
  assert (HI1 : 0 < INP) by (destruct HINP; lia).
  assert (HSW : stk_shz0 s6a_segs m (sp - 288) 4176).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  assert (Hdl : length d = Z.to_nat len) by (subst d; apply fbytes_length).
  assert (Hdz : Z.of_nat (length d) = len) by (rewrite Hdl; lia).
  assert (Hrd : rdn s6a_segs m (zw (INP + cs_next_in (ds_strm s))) (length d) = Some d).
  { rewrite Hdl. subst d. apply (cells_rdn s6a_segs m INP (arr_len (cs_input (ds_strm s)))); try lia. exact Hin. }
  pose proof (Z.mod_pos_bound (cs_adler (ds_strm s)) (2 ^ 64) ltac:(lia)) as ADB.
  pose proof (RBUF RNG m regs strm (W + (ds_strstart s + ds_lookahead s)) more (INP + cs_next_in (ds_strm s)) (cs_avail_in (ds_strm s)) (cs_total_in (ds_strm s)) (cs_adler (ds_strm s) mod 2 ^ 64) S (ds_wrap s) d (sp - 288) (zw (addr! (AddrAU.f_fill_window + 0x4a8)))) as K.
  specialize (K ltac:(lia)).
  specialize (K UST8).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; lia)).
  specialize (K Z0).
  specialize (K Z8).
  specialize (K Z16).
  specialize (K Z56).
  specialize (K Z96m).
  specialize (K ltac:(lia)).
  specialize (K US8).
  specialize (K ltac:(lia)).
  specialize (K C48).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; ap2 1%nat 5%nat)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(lia)).
  specialize (K ltac:(intros E1; rewrite Z.mod_small; [exact (wf_ad1 _ _ _ HW E1) | pose proof (wf_ad1 _ _ _ HW E1) as (A1 & _); lia])).
  specialize (K ltac:(rewrite Hdz; reflexivity)).
  match type of K with ?P -> _ => assert (K_p1 : P) end.
  { intros Hp.
    fold len in Hp |- *.
    split; [exact Hrd|].
    split; [lia|].
    split; [lia|].
    split; [lia|].
    split; [lia|].
    split; [ap2 2%nat 6%nat|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; ap2 2%nat 5%nat|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; ap2 5%nat 6%nat|].
    split; [ap2 1%nat 2%nat|].
    split; [let O := fresh "O" in assert (O : W + (ds_strstart s + ds_lookahead s) + len <= IMG6A_LO \/
                                                    IMG6A_HI <= W + (ds_strstart s + ds_lookahead s))
                     by (off_img2 (W + (ds_strstart s + ds_lookahead s)) len Hm Hlen Vins Vlook Vsl);
                   first [ (clear - O; unfold A_SHGOT, IMG6A_LO, IMG6A_HI in *; lia) | (unfold A_SHGOT, IMG6A_LO, IMG6A_HI in *; lia) ]|].
    split; [let O := fresh "O" in assert (O : W + (ds_strstart s + ds_lookahead s) + len <= IMG6A_LO \/
                                                    IMG6A_HI <= W + (ds_strstart s + ds_lookahead s))
                     by (off_img2 (W + (ds_strstart s + ds_lookahead s)) len Hm Hlen Vins Vlook Vsl);
                   first [ (clear - O; unfold A_SHVAR, IMG6A_LO, IMG6A_HI in *; lia) | (unfold A_SHVAR, IMG6A_LO, IMG6A_HI in *; lia) ]|].
    split; [ap2 0%nat 2%nat|].
    split; [ap2 0%nat 6%nat|].
    split; [intros x Hx; apply MW; lia|].
    split; [apply SIN; lia|].
    split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]|].
    split; [apply (asan_win_rwin m INP ILEN); [exact (WIN ltac:(lia)) | lia | lia | lia | lia]|].
    split; [apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]|].
    apply (amem_rng_subR _ _ _ _ AMW); lia. }
  specialize (K K_p1). clear K_p1.
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; ap2 0%nat 5%nat)).
  specialize (K ltac:(ap2 0%nat 1%nat)).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A;
           eapply shz0_sub; [exact SSZ | lia | lia | lia | lia])).
  specialize (K ltac:(eapply shz0_sub; [exact SSS | lia | lia | lia | lia])).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; apply (amem_rng_subR _ _ _ _ AMZ); unfold zsl_SIZE; lia)).
  specialize (K ltac:(apply (amem_rng_subR _ _ _ _ AMS); unfold dsl_SIZE; lia)).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; intros x Hx; apply MZ; lia)).
  specialize (K ltac:(off_img (p_strm p) 24)).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; off_img (p_strm p + 96) 8)).
  specialize (K RTC).
  specialize (K (proj1 RTC)).
  specialize (K TB).
  specialize (K HMI).
  specialize (K ltac:(unf_stk; unfold HIGHMEM_LO; lia)).
  specialize (K ltac:(lia)).
  specialize (K HSW).
  specialize (K ltac:(intros x Hx; apply MF;
           unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in Hx; lia)).
  specialize (K ltac:(apply ret_ok_zw; [lia | reflexivity])).
  specialize (K ltac:(exact (proj2 (proj2 (proj2 (proj2 HQ)))))).
  specialize (K ltac:(rewrite (proj1 (proj1 HQ)); f_equal; lia)).
  specialize (K H10).
  specialize (K H11).
  specialize (K H12).
  specialize (K FI).
  specialize (K ltac:(unf_stk; eapply rng_sub; [exact FK | lia | lia])).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A; eapply rng_sub; [exact FZ | lia | lia])).
  specialize (K ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_ZS6A;
           unfold shadow_of, nshz, SHB; rewrite !Z.shiftr_div_pow2 by lia; rewrite Z2Nat.id by (first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]);
           eapply rng_sub; [exact FZd | first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] | first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]])).
  specialize (K ltac:(eapply rng_sub; [exact FS | lia | lia])).
  specialize (K ltac:(unfold shadow_of, nshz, SHB; rewrite !Z.shiftr_div_pow2 by lia; rewrite Z2Nat.id by (first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]);
           eapply rng_sub; [exact FSd | first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] | first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]])).
  specialize (K ltac:(intros Hp; fold len in Hp |- *; pose proof (FN ltac:(lia)) as FN'; pose proof (FNw ltac:(lia)) as FNw';
           split; [eapply rng_sub; [exact FN' | lia | lia]|];
           split; [eapply rng_sub; [exact FW | lia | lia]|];
           split; eapply fwf_wsr_sub; [exact FNw' | lia | lia | lia | exact FWw | lia | lia | lia])).
  specialize (K (rb_ck_tabs_of_imgshR RNG FIS)).
  destruct K as (R & m' & Hms & R10 & R2 & Hfr & Hz0 & Hpos & Hgr & HMI' & HSK').
  exists R, m'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.A6A_READ_BUF in Hms.
  replace (zw AddrAU.f_read_buf) with ((waddr! AddrAU.f_read_buf) : word) in Hms by (apply bv_eq; reflexivity).
  replace (zw (addr! (AddrAU.f_fill_window + 0x4a8))) with ((waddr! (AddrAU.f_fill_window + 0x4a8)) : word) in Hms
    by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact R10|]. split; [exact Hfr|].
  split; [intros L0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in Hz0;
          exact (Hz0 L0)|].
  split.
  { intros Hp. destruct (Hpos Hp) as (Rd & C0' & C8' & C16' & C96' & Hag).
    split; [exact Rd|]. split; [exact C0'|].
    split; [exact C8'|]. split; [exact C16'|]. split; [exact C96'|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in Hag. exact Hag. }
  split; [exact Hgr|]. split; [exact HMI'|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in HSK'. exact HSK'.
Qed.

Definition rb_adlA (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (bytes : list Z) : Z :=
  if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s =? 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.adler32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) bytes
  else if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s =? 2 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.crc32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) bytes else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s).

Definition rb_s5A (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (len : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  let off := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s in
  let bytes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) len in
  let s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) off bytes) in
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) - len)) in
  let s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s2) (rb_adlA s bytes)) in
  let s4 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len)) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm s4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len))).

Lemma read_buf_eqA : forall s more,
  0 < rblen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) more ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) more
  = (rb_s5A s (rblen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) more), rblen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) more).
Proof using .
  intros s more Hl.
  assert (EL : (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s))
               = rblen (cs_avail_in (ds_strm s)) more).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a.
    destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))), (Z.ltb_spec (cs_avail_in (ds_strm s)) more); lia. }
  unfold read_buf. cbv zeta. rewrite EL.
  replace (rblen (cs_avail_in (ds_strm s)) more =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold rb_s5A, rb_adlA.
  cbn -[arr_upd arr_slice wrap64 adler32_upd crc32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a
        Z.add Z.sub].
  destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity.
Qed.

Local Ltac rb_zfield HRIk HKk off w v st' upd :=
  let Zs := fresh "Zs" in pose proof HRIk as ((_ & _ & _ & _ & Zs & _) & _);
  exact (RI_updZ _ _ off w v st' HRIk HKk
           ltac:(apply upd; [exact Zs | lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia]) eq_refl ltac:(sub_lf)
           ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; cbn; lia)).
Local Ltac rb_cstl HKk := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL in *; dsred; exact HKk.

Lemma rb_chainA : forall m s len,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s ->
  0 < len -> len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + len <= 2 * ws ->
  let off := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s in
  let d := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) (Z.to_nat len) in
  let bytes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) len in
  let m5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + off)) d)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) - len)))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 96)) (Z_to_le_bytes 8 (rb_adlA s bytes)))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 0)) (Z_to_le_bytes 8 (INP + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len))))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 16)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) + len))) in
  RI m5 (rb_s5A s len) /\ CSTL (rb_s5A s len).
Proof using HAM HD2 HFW HLFimg PV2 ROM_local.
  intros m s len HRI HW HK Hl0 Hl1 Hl2 off d bytes m5. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _).
  destruct Hz as (_ & Hwin & _ & _ & _ & Hin). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat. apart 2%nat 5%nat. apart 2%nat 6%nat.
  assert (Hdl : length d = Z.to_nat len) by (subst d; apply fbytes_length).
  assert (Hib : forall i, cs_next_in (ds_strm s) <= i < cs_next_in (ds_strm s) + Z.of_nat (Z.to_nat len) ->
                0 <= arr_get (cs_input (ds_strm s)) i < 256).
  { intros i Hi. apply (wf_ib _ _ _ HW). lia. }
  set (w' := arr_upd (ds_window s) off bytes).
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_upd; exact Kwl).
  set (m1 := wbytes m (zw (W + off)) d).
  assert (HRI1 : RI m1 (set_window s w')).
  { assert (AGW : agree_out [(W + off, Z.of_nat (length d))] m m1).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply (RI_updW m m1 s w' off (off + len) HRI HK).
    - replace (off + len - off) with (Z.of_nat (length d)) by lia. exact AGW.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6a_segs m W (2 * ws) (arr_get (ds_window s)) off d Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta.
      subst w' bytes.
      rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Kwl, Hdl, arr_slice_length.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat len))), (Z.ltb_spec i (off + Z.max 0 len)),
        (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst d. rewrite fbytes_nth by (try lia; exact Hib).
      unfold arr_slice. rewrite arr_slice_nat_nth by lia. all: try (f_equal; lia). }
  assert (HK1 : CSTL (set_window s w')) by (apply FillWin6aA.CSTL_set_window; [exact HK | exact Hl']).
  set (s1 := set_window s w') in *.
  set (s2 := set_strm s1 (cset_avail_in (ds_strm s1) (cs_avail_in (ds_strm s) - len))).
  set (m2 := wbytes m1 (zw (strm + 8)) (Z_to_le_bytes 4 (cs_avail_in (ds_strm s) - len))).
  assert (HRI2 : RI m2 s2)
    by rb_zfield HRI1 HK1 8 4%nat (cs_avail_in (ds_strm s) - len) (cset_avail_in (ds_strm s1) (cs_avail_in (ds_strm s) - len))
                 zsl_upd_avail_in.
  assert (HK2 : CSTL s2) by (subst s2 s1; rb_cstl HK1).
  set (s3 := set_strm s2 (cset_adler (ds_strm s2) (rb_adlA s bytes))).
  set (m3 := wbytes m2 (zw (strm + 96)) (Z_to_le_bytes 8 (rb_adlA s bytes))).
  assert (HRI3 : RI m3 s3)
    by rb_zfield HRI2 HK2 96 8%nat (rb_adlA s bytes) (cset_adler (ds_strm s2) (rb_adlA s bytes)) zsl_upd_adler.
  assert (HK3 : CSTL s3) by (subst s3; rb_cstl HK2).
  set (s4 := set_strm s3 (cset_next_in (ds_strm s3) (cs_next_in (ds_strm s) + len))).
  set (m4 := wbytes m3 (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm s) + len)))).
  assert (HRI4 : RI m4 s4)
    by rb_zfield HRI3 HK3 0 8%nat (INP + (cs_next_in (ds_strm s) + len))
                 (cset_next_in (ds_strm s3) (cs_next_in (ds_strm s) + len)) zsl_upd_next_in.
  assert (HK4 : CSTL s4) by (subst s4; rb_cstl HK3).
  set (s5 := set_strm s4 (cset_total_in (ds_strm s4) (wrap64 (cs_total_in (ds_strm s) + len)))).
  assert (HRI5 : RI m5 s5)
    by rb_zfield HRI4 HK4 16 8%nat (wrap64 (cs_total_in (ds_strm s) + len))
                 (cset_total_in (ds_strm s4) (wrap64 (cs_total_in (ds_strm s) + len))) zsl_upd_total_in.
  assert (HK5 : CSTL s5) by (subst s5; rb_cstl HK4).
  exact (conj HRI5 HK5).
Qed.

Lemma rb_adler_eqB : forall s P d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> P <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_adler6a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) mod 2 ^ 64) P d
    mod 2 ^ 64 = rb_adlA s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChkAdl.bZ d) mod 2 ^ 64.
Proof using .
  intros s P d HW HP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_adler6a, rb_adlA.
  destruct (Z.eqb_spec (ds_wrap s) 1) as [E1|E1].
  - pose proof (wf_ad1 _ _ _ HW E1) as Hc. pose proof Hc as (Hb & _).
    rewrite (Z.mod_small (cs_adler (ds_strm s))) by lia.
    rewrite (adler32_z_spec_canon _ P d Hc HP). reflexivity.
  - destruct (Z.eqb_spec (ds_wrap s) 2) as [E2|E2].
    + pose proof (wf_ad2 _ _ _ HW E2) as Hb.
      rewrite (Z.mod_small (cs_adler (ds_strm s))) by lia. reflexivity.
    + apply Z.mod_mod. lia.
Qed.

Local Ltac sub_l := repeat first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later ].

Lemma rb_stepA : forall regs m s more,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> RBCREGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw more ->
  0 <= more <= 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) ->
  let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) more in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (fst r) /\ CSTL (fst r) /\ RBCREGS R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (snd r)
    /\ (forall r0 : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.RB_CLOB6A = false ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r0).
Proof using HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s more HRI HW HK HQ H10 H11 H12 Hm Hai r.
  destruct (rb_postA regs m s more HRI HW HK HQ H10 H11 H12 Hm Hai)
    as (R & m' & Hms & R10 & Hfr & Hz0 & Hpos & Hgr & HMI' & HSK').
  open_rbs HRI HW HK.
  apart 0%nat 2%nat. apart 0%nat 5%nat. apart 2%nat 5%nat.
  pose proof Hz as (_ & _ & _ & _ & Zs & _).
  pose proof (zsl_next_in _ _ _ _ _ _ Zs) as Z0. rewrite Z.add_0_r in Z0.
  pose proof (zsl_avail_in _ _ _ _ _ _ Zs) as Z8. pose proof (zsl_total_in _ _ _ _ _ _ Zs) as Z16.
  pose proof (zsl_adler _ _ _ _ _ _ Zs) as Z96.
  assert (Hlen : 0 <= rblen (cs_avail_in (ds_strm s)) more <= cs_avail_in (ds_strm s)
                 /\ rblen (cs_avail_in (ds_strm s)) more <= more)
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a;
        destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) more); lia).
  assert (Er0 : forall len0, len0 = rblen (cs_avail_in (ds_strm s)) more -> len0 <> 0 ->
                 r = (rb_s5A s len0, len0)).
  { intros len0 -> Hn. subst r. apply read_buf_eqA. lia. }
  assert (HSW : stk_shz0 s6a_segs m (sp - 288) 4176).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  set (len := rblen (cs_avail_in (ds_strm s)) more) in *.
  set (off := ds_strstart s + ds_lookahead s) in *.
  set (d := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len)) in *.
  assert (Hdl : length d = Z.to_nat len) by (subst d; apply fbytes_length).
  exists R, m'. split; [exact Hms|].
  assert (HRB : RBCREGS R).
  { unfold FillWinF6aC.RBCREGS, FillWin6aA.LREGSC in *.
    destruct HQ as ((Q2 & Q8 & Q9 & Q19 & Q23 & Q24 & Q25 & Q26 & Q27) & Q18 & Q20 & Q22 & Q1).
    repeat split; (rewrite Hfr by reflexivity); assumption. }
  destruct (Z.eq_dec len 0) as [L0|L0].
  -
    assert (Er : r = (s, 0)).
    { subst r. unfold read_buf. cbv zeta.
      replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with len
        by (subst len; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.rb_len6a;
            destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))), (Z.ltb_spec (cs_avail_in (ds_strm s)) more); lia).
      rewrite L0. reflexivity. }
    rewrite Er. cbn [fst snd].
    assert (HagF : agree_out [(sp - 4464, 4176)] m m').
    { replace (sp - 4464) with (sp - 288 - 4176) by lia.
      apply (DeflKitA6a.stk_out_tighten m m' (sp - 288) 4176 (Hz0 L0) HSW HSK'); lia. }
    split; [apply (RI_below m m' s HRI HK); [unf_stk; replace (288 + (80 + 4096) - 288) with 4176 by lia;
                                             replace (sp - (288 + (80 + 4096))) with (sp - 4464) by lia; exact HagF
                                           | exact Hgr]|].
    split; [exact HK|]. split; [exact HRB|]. split; [rewrite R10; f_equal; exact L0 | exact Hfr].
  -
    destruct (Hpos ltac:(lia)) as (Rd & C0' & C8' & C16' & C96' & Hag).
    rewrite (Er0 len eq_refl L0). cbn [fst snd].
    destruct (rb_chainA m s len HRI HW HK ltac:(lia) ltac:(lia) ltac:(lia)) as (HRI5 & HK5).
    fold off d in HRI5.
    set (bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) in *.
    set (A := rb_adlA s bytes) in *.
    set (m1 := wbytes m (zw (W + off)) d) in *.
    set (m2 := wbytes m1 (zw (strm + 8)) (Z_to_le_bytes 4 (cs_avail_in (ds_strm s) - len))) in *.
    set (m3 := wbytes m2 (zw (strm + 96)) (Z_to_le_bytes 8 A)) in *.
    set (m4 := wbytes m3 (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm s) + len)))) in *.
    set (m5 := wbytes m4 (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm s) + len)))) in *.
    assert (HbZ : bZ d = bytes).
    { subst d bytes. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply (wf_ib _ _ _ HW). lia. }
    set (L6 := [(W + off, len); (strm, 8); (strm + 8, 4); (strm + 12, 4); (strm + 16, 8); (strm + 96, 8)]).
    assert (Hag5 : agree_out L6 m m5).
    { subst m5 m4 m3 m2 m1.
      apply agree_out_wbytes.
      all: tryif (lazymatch goal with |- agree_out _ _ _ => idtac end) then idtac else (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ solve [subst L6; do 4 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia] | solve [subst L6; sub_l] | lia ]).
      apply agree_out_wbytes.
      all: tryif (lazymatch goal with |- agree_out _ _ _ => idtac end) then idtac else (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ solve [subst L6; do 1 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia] | solve [subst L6; sub_l] | lia ]).
      apply agree_out_wbytes.
      all: tryif (lazymatch goal with |- agree_out _ _ _ => idtac end) then idtac else (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ solve [subst L6; do 5 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia] | solve [subst L6; sub_l] | lia ]).
      apply agree_out_wbytes.
      all: tryif (lazymatch goal with |- agree_out _ _ _ => idtac end) then idtac else (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ solve [subst L6; do 2 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia] | solve [subst L6; sub_l] | lia ]).
      apply agree_out_wbytes.
      all: tryif (lazymatch goal with |- agree_out _ _ _ => idtac end) then idtac else (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ solve [subst L6; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia] | solve [subst L6; sub_l] | lia ]).
      apply agree_out_refl. }
    assert (Hgr5 : forall x, m x <> None -> m5 x <> None).
    { intros x Hx. subst m5 m4 m3 m2 m1. repeat apply wbytes_grows. exact Hx. }
    assert (NG6 : forall x, in_franges L6 x -> x < SHB \/ HIGHMEM_LO <= x).
    { intros x Hx. subst L6. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO in AMW, AMZ |- *.
      unfold zsl_SIZE in AMZ.
      first [ (clear - Hx AMW AMZ Hm Hlen Vins Vlook Vsl LW Lstrm; unfold off in *; lia) | lia ]. }
    assert (HSW5 : stk_shz0 s6a_segs m5 (sp - 288) 4176).
    { unfold stk_shz0 in *. eapply shz0_agree; [exact Hag5 | | exact HSW].
      apply DeflKitA6a.nogap_apart_shadow; [exact NG6 | lia | lia | lia]. }
    destruct (rdn_mapped_exR 4 m (strm + 12) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MZ; lia))
      as (pad & Hpad & Hpadl).
    change (Z_to_bv 64 (strm + 12)) with (zw (strm + 12)) in Hpad.
    assert (Hpad' : rdn s6a_segs m' (zw (strm + 12)) 4 = Some pad).
    { rewrite (rdn_agree_out s6a_segs _ m m' (strm + 12) 4 Hag); [exact Hpad | | lia | lia].
      intros x Hx Hin. unfold stk_out in Hin. cbn [in_franges] in Hin.
      destruct Hin as [H|[H|[H|[H|[H|[H|[]]]]]]].
      6: try lia. 5: try lia. 4: try lia. 3: try lia. 2: try lia. 1: try lia.
      pose proof (DeflKitA6a.nogap_apart_shadow [(strm + 12, 4)] (sp - 288 - 4176) 4176
                    ltac:(intros y Hy; cbn [in_franges] in Hy; unfold amem_rng, SHB, HIGHMEM_LO in AMZ |- *;
                          unfold zsl_SIZE in AMZ; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as DS.
      apply (DS x H). cbn [in_franges]. left. lia. }
    assert (HagF : agree_out (stk_out (sp - 288) 4176) m5 m').
    { apply (agree_fillR L6 _ m m5 m').
      - eapply agree_out_weaken; [exact Hag5|]. intros x Hx. apply in_franges_appR. left. exact Hx.
      - eapply agree_out_weaken; [exact Hag|]. intros x Hx.
        unfold stk_out in Hx |- *. subst L6. cbn [in_franges app] in Hx |- *. lia.
      - intros a n Hi. subst L6. cbn [In] in Hi.
        destruct Hi as [E|[E|[E|[E|[E|[E|[]]]]]]]; injection E as <- <-;
          (split; [|split; [lia|split; [lia|split; [lia|]]]]).
        + exists d. split; [|rewrite <- Hdl; exact Rd].
          subst m5 m4 m3 m2. rewrite <- Hdl.
          rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LiaFastL.prune_arith_ctx; lia) | lia ]).
          rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LiaFastL.prune_arith_ctx; lia) | lia ]).
          rewrite ?rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes, ?Hdl; first [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LiaFastL.prune_arith_ctx; lia) | lia ]).
          subst m1. apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia.
        + intros x Hx. split; [apply Hgr5; apply MW; lia | apply Hgr; apply MW; lia].
        + exists (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm s) + len))). split.
          * subst m5. rewrite rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; lia).
            subst m4. rewrite Z.add_0_r.
            exact (cell_write_same s6a_segs m3 strm 8 (INP + (cs_next_in (ds_strm s) + len)) ltac:(lia) ltac:(lia)).
          * replace (INP + (cs_next_in (ds_strm s) + len)) with (INP + cs_next_in (ds_strm s) + len) by lia. exact C0'.
        + intros x Hx. split; [apply Hgr5; apply MZ; lia | apply Hgr; apply MZ; lia].
        + exists (Z_to_le_bytes 4 (cs_avail_in (ds_strm s) - len)). split; [|exact C8'].
          subst m5 m4 m3. rewrite !rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; lia).
          subst m2. exact (cell_write_same s6a_segs m1 (strm + 8) 4 _ ltac:(lia) ltac:(lia)).
        + intros x Hx. split; [apply Hgr5; apply MZ; lia | apply Hgr; apply MZ; lia].
        + exists pad. split; [|exact Hpad'].
          subst m5 m4 m3 m2 m1. rewrite !rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes, ?Hdl; lia). exact Hpad.
        + intros x Hx. split; [apply Hgr5; apply MZ; lia | apply Hgr; apply MZ; lia].
        + exists (Z_to_le_bytes 8 ((cs_total_in (ds_strm s) + len) mod 2 ^ 64)). split; [|exact C16'].
          subst m5.
          replace (Z_to_le_bytes 8 ((cs_total_in (ds_strm s) + len) mod 2 ^ 64))
            with (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm s) + len)))
            by (rewrite wrap64_mod; reflexivity).
          exact (cell_write_same s6a_segs m4 (strm + 16) 8 _ ltac:(lia) ltac:(lia)).
        + intros x Hx. split; [apply Hgr5; apply MZ; lia | apply Hgr; apply MZ; lia].
        + exists (Z_to_le_bytes 8 A). split.
          * subst m5 m4. rewrite !rdn_wbytes_skip by (rewrite ?length_Z_to_le_bytes; lia).
            subst m3. exact (cell_write_same s6a_segs m2 (strm + 96) 8 _ ltac:(lia) ltac:(lia)).
          * etransitivity; [exact C96'|]. f_equal. apply Z_to_le_bytes_eqm.
            change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
            rewrite (rb_adler_eqB s (W + off) d HW ltac:(lia)), HbZ. reflexivity.
        + intros x Hx. split; [apply Hgr5; apply MZ; lia | apply Hgr; apply MZ; lia]. }
    assert (HagT : agree_out [(sp - 4464, 4176)] m5 m').
    { replace (sp - 4464) with (sp - 288 - 4176) by lia.
      apply (DeflKitA6a.stk_out_tighten m5 m' (sp - 288) 4176 HagF HSW5 HSK'); lia. }
    assert (HgrF : forall x, m5 x <> None -> m' x <> None).
    { intros x Hx. destruct (in_franges_decR [(sp - 4464, 4176)] (bv_unsigned x)) as [Hin|Hout].
      - assert (Hn6 : ~ in_franges L6 (bv_unsigned x)).
        { subst L6. cbn [in_franges] in Hin |- *. first [ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LiaFastL.prune_arith_ctx; lia) | lia ]. }
        rewrite (Hag5 x Hn6) in Hx. exact (Hgr x Hx).
      - rewrite (HagT x Hout). exact Hx. }
    split; [apply (RI_below m5 m' _ HRI5 HK5);
            [unf_stk; replace (288 + (80 + 4096) - 288) with 4176 by lia;
             replace (sp - (288 + (80 + 4096))) with (sp - 4464) by lia; exact HagT
            | exact HgrF]|].
    split; [exact HK5|]. split; [exact HRB|]. split; [exact R10 | exact Hfr].
Qed.

Lemma rb_runA : forall regs m s more,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSP regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw more ->
  0 <= more <= 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) <> 0 ->
  let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) more in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (fst r) /\ CSTL (fst r) /\ RBCREGS R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (snd r)
    /\ (forall r0 : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r0).
Proof using HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s more HRI HW HK HL H15 Hm Hai r.
  assert (Hm2 : 0 <= more <= 2 * ws) by (open_wf HW; lia).
  pose proof (FillWinF6aC.rb_callA mem S sp p zp ds ra regs0 ROM RNG) as RC.
  repeat lazymatch type of RC with ?P -> ?Q => specialize (RC ltac:(assumption)) end.
  destruct (RC regs m s more HRI HW HK HL H15 Hm2 Hai) as (R1 & Hms1 & HQ1 & A10 & A11 & A12 & A15 & Hfr1).
  clear RC.
  assert (Hai' : 0 < cs_avail_in (ds_strm s)) by (open_wf HW; lia).
  pose proof (rb_stepA R1 m s more HRI HW HK HQ1 A10 A11 A12 Hm Hai') as RS. cbv zeta in RS.
  destruct RS as (R & m' & Hms2 & HRI' & HK' & HQ' & R10 & Hfr2).
  exists R, m'. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI'|]. split; [exact HK'|]. split; [exact HQ'|]. split; [exact R10|].
  fw_chain.
Qed.

Lemma win_tight : forall mw m' (usp N : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out usp N) mw m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mw usp N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' usp N ->
  sp - 4464 <= usp - N -> usp <= sp - 288 -> 0 < N ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m'.
Proof using HAM HD2 HFW PV2.
  intros mw m' usp N Hag HZ0 HZ1 H1 H2 HN. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  eapply agree_out_weaken; [apply (DeflKitA6a.stk_out_tighten _ _ usp N Hag HZ0 HZ1); lia|].
  intros x [Hx|[]]. cbn [in_franges]. left. lia.
Qed.

Lemma grows_win : forall m mw m',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m' -> (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 4464) 4176 ->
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
  RI mw s' -> CSTL s' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 4464, 4176)] mw m' ->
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
