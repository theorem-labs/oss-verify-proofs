(* ZIB_P, IbA_Cl11p (mmap-port): the P twin of              (       ): CODELENS's repeat fill over the relation
   (cl_fill_rel), on IbA_Cl6p's fill walks: the fill loop at +0x85c (a1 = the slot, a4 = have + copy, a3 = nlen + ndist,
   a0 = len) writes lens[have .. have + copy) = len one trip at a time (fillL), then have + copy to state + 140 (+0x874),
   then the loop's head or its end. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbMem6p IbMem7p IbA_Cl1p IbA_Cl2p IbA_Cl6p
  IbA_ClMp IbA_Cl9p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fillL_snoc : forall (j : nat) (L : arr) (h v : Z),
  fillL L h (S j) v = arr_set (fillL L h j v) (h + Z.of_nat j) (wrap16 v).
Proof.
  induction j as [|j IH]; intros L h v.
  - cbn [fillL]. f_equal. lia.
  - change (fillL L h (S (S j)) v) with (fillL (arr_set L h (wrap16 v)) (h + 1) (S j) v).
    rewrite IH. cbn [fillL]. f_equal. lia.
Qed.

Section ClFill.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the fill loop's head after j trips, c to go (a4 = have + j + c, fixed) *)
  Definition flr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w3 : iw) (len : Z)
             (j c : nat) : Prop :=
    let s3 := w_s w3 in let h := is_have s3 in
    IBMEM v (bset_w bx (wset_s w3 (iset_lens s3 (fillL (is_lens s3) h j len)))) I0 M
    (* zlib 1.4 (                 , STATEMENT EDIT, as IbA_Cl9p.cle): s0 = state + 160 and the spill of out *)
    /\ IBFIX v R /\ IBVARS v w3 R /\ getr R 8 = zw (bc_S v + 160)
    /\ cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
    /\ getr R 11 = zw (h + Z.of_nat j) /\ getr R 14 = zw (h + Z.of_nat j + Z.of_nat c) /\ getr R 10 = zw len
    /\ getr R 13 = zw (is_nlen s3 + is_ndist s3) /\ getr R 12 = zw (is_nlen s3)
    /\ 0 <= len < 65536 /\ 0 <= h /\ h + Z.of_nat j + Z.of_nat c <= is_nlen s3 + is_ndist s3
    /\ is_nlen s3 + is_ndist s3 <= 316 /\ (1 <= c <= 138)%nat
    /\ cell DPImg.psegs M (bc_S v + 148) 4 (is_nlen s3) /\ cell DPImg.psegs M (bc_S v + 152) 4 (is_ndist s3)
    /\ cell DPImg.psegs M (bc_S v + 120) 8 (bc_S v + 1384) /\ cell DPImg.psegs M (bc_S v + 136) 4 (is_lenbits s3).

  Lemma cl_fill_rel : forall (c : nat) (j : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                             (w3 : iw) (len : Z),
    flr bx I0 R M w3 len j c ->
    let s3 := w_s w3 in let h := is_have s3 in
    let s4 := iset_have (iset_lens s3 (fillL (is_lens s3) h (j + c) len)) (h + Z.of_nat (j + c)) in
    exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_FL) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
      /\ ib_mframe v M M1
      /\ pc1 = (if h + Z.of_nat (j + c) <? is_nlen s3 + is_ndist s3 then cl_H else cl_X)
      /\ IBMEM v (bset_w bx (wset_s w3 s4)) I0 M1 /\ IBFIX v R1 /\ IBVARS v w3 R1
      /\ (forall q, reg_in q [11; 15]%bv = false -> getr R1 q = getr R q)
      /\ clcells v s4 M1 /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out.
  Proof.
    induction c as [|c IH]; intros j bx I0 R M w3 len HL; cbv zeta.
    { destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _). lia. }
    pose proof HL as (HM & HF & HV & G25 & C0 & G11 & G14 & G10 & G13 & G12 & Hl & Hh0 & Hhc & Hnn & Hc
                      & C132 & C136 & C104 & C120s).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    set (s3 := w_s w3) in *. set (h := is_have s3) in *. set (L := is_lens s3) in *.
    set (i := h + Z.of_nat j) in *.
    assert (Hi : 0 <= i < 320) by lia.
    set (bxj := bset_w bx (wset_s w3 (iset_lens s3 (fillL L h j len)))) in *.
    pose proof (ibmem_lensw v C bxj I0 M i len HM Hi Hl) as HM1.
    assert (E1 : bset_w bxj (wset_s (b_w bxj) (iset_lens (w_s (b_w bxj)) (arr_set (is_lens (w_s (b_w bxj))) i len)))
                 = bset_w bx (wset_s w3 (iset_lens s3 (fillL L h (S j) len)))).
    { subst bxj. cbn [b_w bset_w w_s wset_s is_lens iset_lens]. rewrite fillL_snoc. rewrite wrap16_id by lia.
      reflexivity. }
    rewrite E1 in HM1. clear E1.
    assert (Wl : forall a n x, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                   (a + Z.of_nat n <= bc_S v + 168 + 2 * i \/ bc_S v + 168 + 2 * i + 2 <= a) ->
                   cell DPImg.psegs M a n x ->
                   cell DPImg.psegs (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len)) a n x).
    { intros a n x H0 H1 Ha Cx. apply cell_write_other; [exact Cx| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    destruct c as [|c'].
    - (* the last trip *)
      destruct (cl_fill_last M R (bc_S v) i len (is_nlen s3 + is_ndist s3) F26 F23 G11
                  ltac:(rewrite G14; f_equal; unfold i; lia) G10 G13 ltac:(lia) ltac:(lia) CS3 Hi ltac:(lia) Hl
                  ltac:(intros x Hx; apply MmS; lia) ltac:(intros x Hx; apply MmS; lia))
        as (R1 & pc1 & MS & Epc & R1_11 & FR1).
      replace (bc_S v + i * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * i) in MS by lia.
      exists R1, (wbytes (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len))
                         (zw (bc_S v + 156)) (Z_to_le_bytes 4 (i + 1))), pc1.
      split; [exact MS|].
      split.
      { eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia. }
      split; [rewrite Epc; replace (h + Z.of_nat (j + 1)) with (i + 1) by (unfold i; lia); reflexivity|].
      assert (W2 : forall a n x, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                     (a + Z.of_nat n <= bc_S v + 156 \/ bc_S v + 160 <= a) ->
                     (a + Z.of_nat n <= bc_S v + 168 + 2 * i \/ bc_S v + 168 + 2 * i + 2 <= a) ->
                     cell DPImg.psegs M a n x ->
                     cell DPImg.psegs (wbytes (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len))
                                              (zw (bc_S v + 156)) (Z_to_le_bytes 4 (i + 1))) a n x).
      { intros a n x H0 H3 H1 H2 Cx. apply cell_write_other; [apply Wl; [exact H0 | exact H3 | exact H2 | exact Cx]| ..];
          rewrite ?length_Z_to_le_bytes; lia. }
      split.
      { pose proof (ibmem_sfree v C _ I0 (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len))
                      (bc_S v + 156) (Z_to_le_bytes 4 (i + 1)) HM1
                      ltac:(right; right; rewrite length_Z_to_le_bytes; cbn; lia)) as HM2.
        apply (ibmem_same v _ I0 _ _ HM2); cbn [b_w bset_w w_s wset_s]; try reflexivity.
        split; [cbn [is_lens iset_have iset_lens]; f_equal; f_equal; lia|]. repeat split. }
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact FR1|].
      split.
      { unfold clcells. cbn [is_nlen is_ndist is_have is_lenbits iset_have iset_lens]. fold s3.
        split; [apply W2; [lia | cbn; lia | cbn; lia | cbn; lia |exact C132]|].
        split; [apply W2; [lia | cbn; lia | cbn; lia | cbn; lia |exact C136]|].
        split; [replace (h + Z.of_nat (j + 1)) with (i + 1) by (unfold i; lia); apply cell_write_same; lia|].
        split; [apply W2; [lia | cbn; lia | cbn; lia | cbn; lia |exact C104]|].
        apply W2; [lia | cbn; lia | cbn; lia | cbn; lia |exact C120s]. }
      unfold IB_FRAME; apply W2; [lia | cbn; lia | cbn; lia | cbn; lia |exact C0].
    - (* more to come *)
      destruct (cl_fill_iter M R (bc_S v) i (h + Z.of_nat j + Z.of_nat (S (S c'))) len F23 G11 G14 G10
                  ltac:(lia) ltac:(lia) Hi ltac:(lia) Hl ltac:(intros x Hx; apply MmS; lia))
        as (R1 & MS & R1_11 & FR1).
      replace (bc_S v + i * 2 ^ 1 + 168) with (bc_S v + 168 + 2 * i) in MS by lia.
      assert (HL1 : flr bx I0 R1 (wbytes M (zw (bc_S v + 168 + 2 * i)) (Z_to_le_bytes 2 len)) w3 len (S j) (S c')).
      { unfold flr. fold s3 h L.
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [rewrite FR1 by reflexivity; exact G25|].
        split; [unfold IB_FRAME; apply Wl; [lia | cbn; lia | cbn; lia |exact C0]|].
        split; [rewrite R1_11; f_equal; unfold i; lia|]. split; [rewrite FR1 by reflexivity; rewrite G14; f_equal; lia|].
        split; [rewrite FR1 by reflexivity; exact G10|]. split; [rewrite FR1 by reflexivity; exact G13|].
        split; [rewrite FR1 by reflexivity; exact G12|].
        split; [exact Hl|]. split; [exact Hh0|]. split; [lia|]. split; [exact Hnn|]. split; [lia|].
        split; [apply Wl; [lia | cbn; lia | cbn; lia |exact C132]|].
        split; [apply Wl; [lia | cbn; lia | cbn; lia |exact C136]|].
        split; [apply Wl; [lia | cbn; lia | cbn; lia |exact C104]|].
        apply Wl; [lia | cbn; lia | cbn; lia |exact C120s]. }
      destruct (IH (S j) bx I0 R1 _ w3 len HL1) as (R2 & M2 & pc2 & MS2 & MF2 & Epc2 & HM2 & HF2 & HV2 & FR2 & CC2 & C02).
      exists R2, M2, pc2.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|].
      split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
      replace (S j + S c')%nat with (j + S (S c'))%nat in Epc2, HM2, CC2 by lia.
      split; [exact Epc2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      split; [intros q Hq; rewrite (FR2 q Hq); exact (FR1 q Hq)|]. split; [exact CC2 | exact C02].
  Qed.
End ClFill.
