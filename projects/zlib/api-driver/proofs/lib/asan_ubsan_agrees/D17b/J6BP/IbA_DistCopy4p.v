(*         (ZIB_P,           ): the P twin of        's                   on the plain dsl build: MATCH's byte loop
   over the relation. From dc_L with k bytes to copy (from = to + (dp - dn) in the window; a0 = dp - dn, a2 = the
   loop's end window + to + k, s11 = window + to), the machine against copy_self_nat on the window: k turns of
   *put++ = *from++, each byte read after the earlier writes, to dc_E. Only the window's [to, to + k) is written. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbMem6p IbA_DistSp IbA_DistCopy0p
  IbA_DistCopy1p IbA_DistCopy2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma le_bytes1 : forall x, 0 <= x < 256 -> bv_unsigned (nth 0 (Z_to_le_bytes 1 x) (Z_to_bv 8 0)) = x.
Proof. intros x Hx. cbn [Z_to_le_bytes nth]. apply Z_to_bv_small. unfold bv_modulus. cbn. lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Bytes.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dc_bytes : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                          (from to dp dn : Z),
    IBMEM v b I0 M -> (1 <= k)%nat ->
    (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xe5c .. + 0xe70): put is s10 (x26) *)
    getr R 10 = zw (dp - dn) -> getr R 12 = zw (bc_W v + to + Z.of_nat k) -> getr R 26 = zw (bc_W v + to) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 ->
    from = to + (dp - dn) -> 0 <= to -> 0 <= from -> to + Z.of_nat k <= bc_WN v -> from + Z.of_nat k <= bc_WN v ->
    arr_len (is_window (w_s (b_w b))) = bc_WN v ->
    (forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256) ->
    exists R' M', msteps DPImg.psegs (mkst R (zw dc_L) M s6p_rom) (mkst R' (zw dc_E) M' s6p_rom)
      /\ agree_out [(bc_W v + to, Z.of_nat k)] M M' /\ (forall x : word, M x <> None -> M' x <> None)
      /\ IBMEM v (bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                   (copy_self_nat (is_window (w_s (b_w b))) from to k)))) I0 M'
      /\ getr R' 26 = zw (bc_W v + to + Z.of_nat k)
      /\ (forall q, reg_in q [13; 14; 26]%bv = false -> getr R' q = getr R q).
  Proof.
    induction k as [|k IH]; intros b I0 R M from to dp dn HM Hk H10 H12 H27 Hdp Hdn Ef Hto Hfr Htk Hfk Hwl Hwb;
      [lia|].
    pose proof C as C'.
    destruct C' as [_ _ _ _ _ CW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct CW as (CW1 & CW2 & CW3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ Mwc _ _ _ _ _ _ _ _ _ _ _ MmW _ _].
    pose proof (Mwc from ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_1_l in Cby.
    pose proof (Hwb from ltac:(lia)) as Hby.
    replace (bc_W v + from) with (bc_W v + to + (dp - dn)) in Cby by lia.
    assert (WP : forall x : word, bc_W v + to <= bv_unsigned x < bc_W v + to + 1 -> M x <> None)
      by (intros x Hx; apply MmW; lia).
    (* the byte into the window, over the relation *)
    pose proof (ibmem_win v C b I0 M to (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from))
                  (is_window (w_s (b_w b))) from HM Hto
                  ltac:(rewrite length_Z_to_le_bytes; cbn; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                  ltac:(intros k0 Hk0; rewrite length_Z_to_le_bytes in Hk0; cbn in Hk0;
                        replace k0 with 0 by lia; rewrite Z.add_0_r; apply le_bytes1; exact Hby)) as HM1.
    set (b1 := bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                 (arr_blit (is_window (w_s (b_w b))) to (is_window (w_s (b_w b))) from
                    (Z.of_nat (length (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)))))))) in HM1.
    assert (Eb1 : is_window (w_s (b_w b1))
                  = arr_set (is_window (w_s (b_w b))) to (arr_get (is_window (w_s (b_w b))) from)) by reflexivity.
    assert (MG : forall x : word, M x <> None ->
                 wbytes M (zw (bc_W v + to)) (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)) x <> None)
      by (intros x Hx; apply wbytes_grows, Hx).
    assert (AO : agree_out [(bc_W v + to, Z.of_nat (S k))] M
                   (wbytes M (zw (bc_W v + to)) (Z_to_le_bytes 1 (arr_get (is_window (w_s (b_w b))) from)))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      unfold sub_franges. intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [in_franges]. cbn in Hx. lia. }
    destruct k as [|k].
    - (* the last byte *)
      destruct (dc_byte_last M R (bc_W v + to) dp dn (arr_get (is_window (w_s (b_w b))) from) H10
                  ltac:(rewrite H12; f_equal; lia) H27
                  ltac:(lia) ltac:(lia) Hdp Hdn ltac:(lia) ltac:(lia) Hby Cby WP)
        as (R1 & MS & R1_27 & FR1).
      eexists R1, _. split; [exact MS|]. split; [exact AO|]. split; [exact MG|].
      split; [exact HM1|]. split; [rewrite R1_27; f_equal; lia|].
      exact FR1.
    - (* one byte, then the rest *)
      destruct (dc_byte_more M R (bc_W v + to) dp dn (bc_W v + to + Z.of_nat (S (S k)))
                  (arr_get (is_window (w_s (b_w b))) from)
                  H10 H12 H27 ltac:(lia) ltac:(lia) ltac:(lia) Hdp Hdn ltac:(lia) ltac:(lia) Hby Cby WP)
        as (R1 & MS1 & R1_27 & FR1).
      destruct (IH b1 I0 R1 _ (from + 1) (to + 1) dp dn HM1 ltac:(lia)
                  ltac:(rewrite FR1 by reflexivity; exact H10)
                  ltac:(rewrite FR1 by reflexivity; rewrite H12; f_equal; lia)
                  ltac:(rewrite R1_27; f_equal; lia)
                  Hdp Hdn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(rewrite Eb1, arr_len_set; exact Hwl)
                  ltac:(intros i Hi; rewrite Eb1, arr_get_set;
                        destruct ((to =? i) && arr_inb (is_window (w_s (b_w b))) to); [exact Hby | exact (Hwb i Hi)]))
        as (R2 & M2 & MS2 & AO2 & MG2 & HM2 & R2_27 & FR2).
      exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      split.
      { eapply agree_out_trans; [exact AO|].
        eapply agree_out_weaken; [exact AO2|]. intros x Hx. cbn [in_franges] in Hx |- *. lia. }
      split; [intros x Hx; apply MG2, MG, Hx|].
      split; [exact HM2|]. split; [rewrite R2_27; f_equal; lia|].
      intros q Hq. rewrite FR2 by exact Hq. apply FR1. exact Hq.
  Qed.
End Bytes.
End FXG.
