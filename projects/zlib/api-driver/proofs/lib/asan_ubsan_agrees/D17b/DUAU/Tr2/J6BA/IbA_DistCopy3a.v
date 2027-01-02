(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                        no
   machine step of its own; over       's both walk IbA_DistCopy2a.dk_byte. le_bytes1a and ibmem_win1 keep the
   template's words; dk_bytes differs from the template in REGISTERS only: the byte count is a3 (x13; ASan a4,
   x14), the shadow base s7 (x23; ASan s9, x25), and ONE NEW premise, t3 (x28) = 2 (the both byte loop checks
   `from + 1` and `put + 1` against it); the frame gains x13. The both window pointer is above 0 by the context
   (bx_W), which the walk's premise 0 < W asks. *)
(* ZIB_A, arm group LEN (g-residue,           ): MATCH's byte loop over the walk's relation on the dsl ASan image (the
   twin of                    ). From the byte loop's head dk_L with k bytes to copy (from = to + (dp - dn) in the
   window; a0 = s6 = window + to, a2 = dp - dn, a4 = k), the machine against copy_self_nat on the window: k turns of
   *put++ = *from++ (IbA_DistCopy2a.dk_byte), each byte read after the earlier writes, to the trip's end dk_X. Only
   the window's [to, to + k) is written. ibmem_win1: IBMEM across a plain store into the window (IbWin6a.ibmem_wcpy,
   the store itself standing for the callee's memory). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma le_bytes1a : forall x, 0 <= x < 256 -> bv_unsigned (nth 0 (Z_to_le_bytes 1 x) (Z_to_bv 8 0)) = x.
Proof. intros x Hx. cbn [Z_to_le_bytes nth]. apply Z_to_bv_small. unfold bv_modulus. cbn. lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Win1.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).

  (** a plain store into the window: the model's window takes the blit (as J6BP/IbMem6p.ibmem_win) *)
  Lemma ibmem_win1 : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (d : Z) (bs : list byte) (src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (so : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> 0 <= d -> d + Z.of_nat (length bs) <= WN ->
    d + Z.of_nat (length bs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    (forall k, 0 <= k < Z.of_nat (length bs) -> bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get src (so + k)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_blit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) d src so (Z.of_nat (length bs)))))) I0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + d)) bs).
  Proof using C.
    intros b I0 M d bs src so HM Hd0 HdW Hdl Hsrc.
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & _ & _ & _ & _ & _ & Am_W & _).
    unfold IB_CSTK in Am_C, CC'1.
    assert (CSPm : CSP mod 8 = 0) by (clear - CC'3; Z.div_mod_to_equations; lia).
    apply (ibmem_wcpy v C b I0 M _ d bs src so HM Hd0 HdW Hdl Hsrc).
    - apply agree_out_refl.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      pose proof (proj2 (proj1 (stk16_split M CSP CSPm ltac:(lia)) Stk)) as S4.
      unfold Callee6a.AM_STK. unfold StackA.stk_shz0 in S4 |- *.
      eapply ShadowE1.shz0_agree with (F := [(W + d, Z.of_nat (length bs))]); [| | exact S4].
      + apply agree_out_wbytes; [apply agree_out_refl | lia | lia |].
        intros x Hx. cbn [in_franges]. lia.
      + intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        assert (AmC4 : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
        exact (no_shadow_in W WN (CSP - 4096) 4096 x Am_W AmC4 ltac:(lia) ltac:(lia) Hx).
    - intros x Hx. apply wbytes_grows, Hx.
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | lia |].
      intros x Hx. apply (bm_map_W _ _ _ _ HM). lia.
  Qed.
End Win1.

Section Bytes.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v).

  Lemma dk_bytes : forall (k : nat) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                          (from to dp dn : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> (1 <= k)%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + to) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + to) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dp - dn) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat k) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> Z.of_nat k < 2 ^ 31 ->
    from = to + (dp - dn) -> 0 <= to -> 0 <= from -> to + Z.of_nat k <= WN -> from + Z.of_nat k <= WN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) = WN ->
    (forall i, 0 <= i < WN -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) i < 256) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy1a.dk_L) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy2a.dk_X) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(W + to, Z.of_nat k)] M M' /\ (forall x : word, M x <> None -> M' x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.copy_self_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) from to k)))) I0 M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + to + Z.of_nat k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + to + Z.of_nat k)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + to + Z.of_nat k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 15; 16; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using C FP.
    induction k as [|k IH];
      intros b I0 R M from to dp dn HM Hk H10 H22 H12 H14 H24 H28 Hdp Hdn Hkb Ef Hto Hfr Htk Hfk Hwl Hwb; [lia|].
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & Am_W & _).
    assert (HWT : W + WN <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    pose proof (bm_win _ _ _ _ HM) as Mwc.
    pose proof (Mwc from ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_1_l in Cby.
    pose proof (Hwb from ltac:(lia)) as Hby.
    replace (W + from) with (W + to + (dp - dn)) in Cby by lia.
    assert (WP : forall x : word, W + to <= bv_unsigned x < W + to + 1 -> M x <> None)
      by (intros x Hx; apply (bm_map_W _ _ _ _ HM); lia).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & ZW & _).
    pose proof (fp_W v RNG FP) as RW. pose proof (fp_shW v RNG FP) as RWsh.
    (* the byte into the window, over the relation *)
    pose proof (ibmem_win1 v C b I0 M to (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from))
                  (is_window (w_s (b_w b))) from HM Hto
                  ltac:(rewrite length_Z_to_le_bytes; cbn; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                  ltac:(intros k0 Hk0; rewrite length_Z_to_le_bytes in Hk0; cbn in Hk0;
                        replace k0 with 0 by lia; rewrite Z.add_0_r; apply le_bytes1a; exact Hby)) as HM1.
    set (b1 := bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                 (arr_blit (is_window (w_s (b_w b))) to (is_window (w_s (b_w b))) from
                    (Z.of_nat (length (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)))))))) in HM1.
    assert (Eb1 : is_window (w_s (b_w b1))
                  = arr_set (is_window (w_s (b_w b))) to (arr_get (is_window (w_s (b_w b))) from)) by reflexivity.
    assert (MG : forall x : word, M x <> None ->
                 wbytes M (zw (W + to)) (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)) x <> None)
      by (intros x Hx; apply wbytes_grows, Hx).
    assert (AO : agree_out [(W + to, Z.of_nat (S k))] M
                   (wbytes M (zw (W + to)) (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      unfold sub_franges. intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. cbn in Hx. lia. }
    destruct (dk_byte M R W WN (W + to) dp dn (Z.of_nat (S k)) (arr_get (is_window (w_s (b_w b))) from) RNG
                H10 H22 H12 H14 H24 H28 ltac:(lia) ltac:(lia) HWT ltac:(lia) ltac:(lia) Hdp Hdn ltac:(lia) Hby Am_W ZW
                Cby WP RW RWsh)
      as (R1 & MS1 & R1_10 & R1_22 & R1_15 & R1_14 & FR1).
    destruct k as [|k].
    - (* the last byte *)
      replace (Z.of_nat 1 =? 1) with true in MS1 by reflexivity.
      eexists R1, _. split; [exact MS1|]. split; [exact AO|]. split; [exact MG|].
      split; [exact HM1|].
      split; [rewrite R1_10; f_equal; lia|]. split; [rewrite R1_22; f_equal; lia|].
      split; [rewrite R1_15; f_equal; lia|]. split; [rewrite R1_14; f_equal; lia|].
      exact FR1.
    - (* one byte, then the rest *)
      rewrite (proj2 (Z.eqb_neq (Z.of_nat (S (S k))) 1) ltac:(lia)) in MS1.
      destruct (IH b1 I0 R1 _ (from + 1) (to + 1) dp dn HM1 ltac:(lia)
                  ltac:(rewrite R1_10; f_equal; lia) ltac:(rewrite R1_22; f_equal; lia)
                  ltac:(rewrite FR1 by reflexivity; exact H12) ltac:(rewrite R1_14; f_equal; lia)
                  ltac:(rewrite FR1 by reflexivity; exact H24) ltac:(rewrite FR1 by reflexivity; exact H28)
                  Hdp Hdn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(rewrite Eb1, arr_len_set; exact Hwl)
                  ltac:(intros i Hi; rewrite Eb1, arr_get_set;
                        destruct ((to =? i) && arr_inb (is_window (w_s (b_w b))) to); [exact Hby | exact (Hwb i Hi)]))
        as (R2 & M2 & MS2 & AO2 & MG2 & HM2 & R2_10 & R2_22 & R2_15 & R2_14 & FR2).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split.
      { eapply agree_out_trans; [exact AO|].
        eapply agree_out_weaken; [exact AO2|]. intros x Hx. cbn [in_franges] in Hx |- *. lia. }
      split; [intros x Hx; apply MG2, MG, Hx|].
      split; [exact HM2|].
      split; [rewrite R2_10; f_equal; lia|]. split; [rewrite R2_22; f_equal; lia|].
      split; [rewrite R2_15; f_equal; lia|]. split; [exact R2_14|].
      intros q Hq. rewrite FR2 by exact Hq. apply FR1. exact Hq.
  Qed.
End Bytes.
End FXG.
