(*                      (             , api r2         , ASan pin         , lps         ): the r2 edition of the 11-15
           D17b/DUA/Sp/A_stgFA.v (       , replay-free). r2's ASan stage_bytes has the SAME fill loop as 11-15 (checked
   on the r2 listing, symbol + offset): head stage_bytes + 0x134, the j to the epilogue at + 0x188, the partial granule
   out of line at + 0x18c (blt back to the mul at + 0x16c); the same registers (s0 = the count, s1 = D + j, a0 = V + 168,
   a2 = shadow(V + 168), a3 = lo32(rand_mult) built at + 0x11c / + 0x128, a4 = rounds left, s2 = V, s3 = SHB). So the
   text is the 11-15 one: imports re-pointed to the r2 roots (ShadowA StackA ShadowWrA LayoutA A_u16 -> D17b/DUA/Tr2,
   ShadowKitA A_flag A_u32 -> D17b/DUA/Tr2/Sp), the code points AddrA.f_stage_bytes + 0x134 / + 0x188 as before, and
   the comments' 11-15 absolute addresses replaced by symbol + offset.
           (ASan stage site,           ): stage_bytes' filler on the dsl ASan image (P_stage's tr_sfill_loop and
   stageP_fill_path): the inline loop, one byte per round: V's rng word through its shadow check, xorshift, the word
   stored back, the destination byte's shadow check (lb; a partial granule out of line at + 0x18c), the byte
   (rng * lo32(rand_mult)) >> 24 stored at D + j. The model pieces (mbyte, fillw, fillw_fb) are P_trM27's, image-free,
   restated. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_FL_LOOP : Z := (addr! (AddrA.f_stage_bytes + 0x134)).   (** the fill loop's head *)
Definition A_FL_DONE : Z := (addr! (AddrA.f_stage_bytes + 0x188)).   (** j to the epilogue (+ 0x1c4) *)

(** the byte a round stores (P_trM27.mbyte) *)
Definition mbyteS (x' : Z) : Z := Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24.

(** the stepper's xorshift (P_trM27.xs_eq) *)
Lemma xs_eqS : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.land (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25) 18446744073709551615) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof.
  intros x. unfold DslState.xorshift_next, DslBytes.shr64, DslBytes.shl64, DslBytes.m64. change DslBytes.ones64 with 18446744073709551615.
  rewrite (Z.lxor_comm (Z.shiftr x 12) x). set (x1 := Z.lxor x (Z.shiftr x 12)).
  rewrite (Z.lxor_comm (Z.land (Z.shiftl x1 25) _) x1). set (x2 := Z.lxor x1 _).
  rewrite (Z.lxor_comm (Z.shiftr x2 27) x2). reflexivity.
Qed.

(** ... in the ASan stepper's form (the shift's wrap as [mod 2^64]) *)
Lemma xs_eqA : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof.
  intros x. rewrite <- xs_eqS. change 18446744073709551616 with (2 ^ 64). rewrite <- !Z.land_ones by lia.
  change (Z.ones 64) with 18446744073709551615. reflexivity.
Qed.

(** the stored byte in the ASan stepper's form *)
Lemma mbyte_eqA : forall x, Z.shiftr (x * 1332534557 mod 18446744073709551616) 24 = mbyteS x.
Proof.
  intros x. unfold mbyteS. change 18446744073709551616 with (2 ^ 64). rewrite <- Z.land_ones by lia.
  change (Z.ones 64) with 18446744073709551615. reflexivity.
Qed.

(** the machine's fill from index [i] (P_trM27.fillw) *)
Fixpoint fillwS (k : nat) (i : Z) (x : Z) (bs : list byte) : list byte * Z :=
  match k with
  | O => (bs, x)
  | S k' => let x' := DslState.xorshift_next x in fillwS k' (i + 1) x' (upd bs (Z.to_nat i) (Z_to_bv 8 (mbyteS x')))
  end.

(** A_minvA.nshz_val, restated *)
Lemma nshz_valS : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma le1_litS : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma mbyte_fill_byteS : forall x, (Z_to_bv 8 (mbyteS x) : bv 8) = Z_to_bv 8 (DslState.fill_byte x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with (2 ^ 8).
  unfold mbyteS, DslState.fill_byte, DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  change DslState.rand_mult_lo with 1332534557. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite !Z.mod_pow2_bits_low by lia.
    rewrite <- (Z.mod_pow2_bits_low (x * 1332534557) 32 (n + 24)) by lia.
    rewrite <- (Z.mod_pow2_bits_low (x mod 2 ^ 32 * 1332534557) 32 (n + 24)) by lia.
    rewrite <- Zmult_mod_idemp_l. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** the machine's in-place fill = the model's list spliced in at [i] (P_trM27.fillw_fb) *)
Lemma fillw_fbS : forall k i x (bs : list byte), 0 <= i -> (Z.to_nat i + k <= length bs)%nat ->
  fillwS k i x bs = (firstn (Z.to_nat i) bs ++ map (Z_to_bv 8) (fb_list k x) ++ skipn (Z.to_nat i + k) bs, fb_last k x).
Proof.
  induction k as [|k IH]; intros i x bs I0 LEN; cbn [fillwS fb_list fb_last].
  - cbn [map app]. rewrite Nat.add_0_r, firstn_skipn. reflexivity.
  - set (b' := Z_to_bv 8 (mbyteS (DslState.xorshift_next x)) : byte).
    rewrite (IH (i + 1) (DslState.xorshift_next x) (upd bs (Z.to_nat i) b') ltac:(lia) ltac:(rewrite upd_length; lia)).
    f_equal.
    destruct (upd_app_split bs (Z.to_nat i) b' ltac:(lia)) as (pre & y & post & E & Hlen & Hupd).
    rewrite Hupd, E. replace (Z.to_nat (i + 1)) with (S (length pre)) by lia. rewrite <- Hlen.
    rewrite (firstn_app (S (length pre))), firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. cbn [firstn].
    rewrite (firstn_app (length pre)). rewrite (firstn_all2 pre) by lia. rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    rewrite (skipn_app (S (length pre) + k)), (skipn_all2 pre) by lia. replace (S (length pre) + k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite (skipn_app (length pre + S k)), (skipn_all2 pre) by lia. replace (length pre + S k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite <- app_assoc. cbn [app map]. subst b'. rewrite mbyte_fill_byteS. reflexivity.
Qed.

Section FillA.
  Context {rc : runConstT}.

  (** the loop from round [j] of [n] (k = n - j rounds left), D's first n bytes [bs] *)
  Lemma tr_fillA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (vA D j n NC a4v : Z) (bs : list byte) (v : vmc)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> AddrA.img_hi <= vA -> amem_rng vA VSIZE -> VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m ->
    rw_cells psegs m D [CB (length bs) bs] -> 0 < D -> Z.of_nat (length bs) = n -> n <= NC -> amem_rng D NC -> AddrA.img_hi <= D ->
    (D + n <= vA \/ vA + VSIZE <= D) ->
    0 <= j < n -> Z.of_nat k = n - j -> a4v = n - j ->
    shz0 psegs m vA VSIZE -> shz psegs m D NC ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) -> rng RNG D n ->
    rng RNG (shadow_of D) (Z.of_nat (nshz D NC)) ->
    (forall (m' : mem) (y15 y16 y17 : word),
       let '(bs', x') := fillwS k j (mv_rng v) bs in
       VAT psegs m' vA (set_rng v x') -> rw_cells psegs m' D [CB (length bs) bs'] ->
       munch [(D, D + n); (vA + 168, vA + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz n) (wz (D + n)) (wz (vA + 168)) (wz (D + n))
                                 (wz (Z.shiftr vA 3 + SHB + 21)) (wz 1332534557) (wz 0) y15 y16 y17 (wz vA) (wz SHB)
                                 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_FL_DONE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz n) (wz (D + j)) (wz (vA + 168)) (wz (D + j))
                              (wz (Z.shiftr vA 3 + SHB + 21)) (wz 1332534557) (wz a4v) x15 x16 x17 (wz vA) (wz SHB)
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_FL_LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31; intros AL VIM RV V WF MI BS D0 LN NCn DAM DIM SEP JR KE A4 SZV SZD FV FVS FD FDS K;
      [lia|].
    unfold A_FL_LOOP, A_FL_DONE in *. unfold VSIZE in *.
    pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
    pose proof (munch_refl [(D, D + n); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (DB47 : 0 <= D /\ D + NC <= 2 ^ 47) by (unfold amem_rng, SHB in DAM; lia).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof FVS as FVS0. pose proof FDS as FDS0.
    pose proof SZV as SZV'. unfold shz0 in SZV'. rewrite N81 in SZV'. unfold shadow_of in SZV'.
    rewrite N81 in FVS. unfold shadow_of in FVS, FDS. change (Z.of_nat 81) with 81 in FVS.
    (* the shadow facts ride through the stores by MU (the kit drops read-only facts at a store) *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(D, D + n); (vA + 168, vA + 176)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZDh : id (shz psegs m D NC)) by exact SZD. clear SZD.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV. clear SZV.
    vat_open V.
    (* lbu a5,0(a2) = shadow(V+168) ; bnez (not taken) *)
    shz_rd SZV' 21. zstep. zstep. if_false. clear SZV'.
    (* ld rng ; srl ; xor ; sll ; xor ; srl ; xor *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite xs_eqA.
    pose proof (xorshift_next_range (mv_rng v) RR) as XR. set (x' := DslState.xorshift_next (mv_rng v)) in *.
    (* srl a6,a1,3 ; sd rng ; add a6,a6,s3 *)
    zstep. zstep. zstep.
    (* lb a6 = shadow(D + j): D's shadow facts at the current memory, then the read *)
    lazymatch goal with M : munch _ m ?mf |- _ =>
      assert (SZDf : shz psegs mf D NC)
        by (unfold id in SZDh; eapply A_u32.shz_munch; [| | | exact BAND| exact SZDh| exact M]; clear - DB47 JR NCn; lia) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegs mc D NC (D + j) ltac:(clear - DB47 JR NCn; lia) ltac:(clear - DB47 JR NCn; lia)
                  ltac:(clear - DB47 JR NCn; lia) SZDf ltac:(clear - DB47 JR NCn; lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZDf.
    assert (QSin : Z.shiftr D 3 + SHB <= Z.shiftr (D + j) 3 + SHB
                   /\ Z.shiftr (D + j) 3 + SHB + 1 <= Z.shiftr D 3 + SHB + Z.of_nat (nshz D NC)).
    { clear - DB47 JR NCn. rewrite nshz_valS by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (D / 8 <= (D + j) / 8) by (apply Z.div_le_mono; lia).
      assert ((D + j) / 8 <= (D + NC - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QS := Z.shiftr (D + j) 3 + SHB) in *.
    set (SDB := Z.shiftr D 3 + SHB) in *. set (NDB := Z.of_nat (nshz D NC)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [K0|KN].
    (* a whole granule: shadow byte 0, bnez not taken ; mul *)
    1: (subst ks; zstep; if_false; zstep).
    (* the last, partial granule: bnez taken to + 0x18c, (D + j) & 7 < ks: blt back to + 0x16c (and its mul) *)
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K3; clear K3;
        zstep; zstep;
        rewrite (lts_land7 (D + j) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
        zstep).
    (* addi a4,-1 ; addi a1,1 ; srl a5,24 *)
    all: zstep; zstep; zstep.
    all: rewrite mbyte_eqA.
    all: assert (MBR : 0 <= mbyteS x' < 2^64)
           by (unfold mbyteS; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
               rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia));
               split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    (* sb byte -> D + j : a symbolic-index store into D's bytes *)
    all: pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
    all: pose proof (u8arr_store_ok psegs _ _ _ j (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
    all: zstep; rewrite ?le1_litS by lia.
    all: pose proof (u8arr_write psegs _ _ _ j (Z_to_bv 8 (mbyteS x')) DA ltac:(lia)) as DA2; clear DA BS; store_done.
    all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS; rewrite upd_length in BS; clear DA2.
    (* addi s1,1 ; bnez a4 *)
    all: zstep; zstep.
    all: destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
    (* the last round: bnez not taken, at the jump to the epilogue *)
    1,3: brF_f Br; clear Br; assert (k = 0%nat) by lia; subst k; cbn [fillwS] in K;
         replace (D + j + 1) with (D + n) by lia; replace (a4v + -1) with 0 by lia;
         eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
    (* another round *)
    all: brF_t Br; clear Br.
    all: replace (D + j + 1) with (D + (j + 1)) by lia.
    all: eapply (IH Q RNG vA D (j + 1) n NC _ (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyteS x'))) (set_rng v x'));
           [ exact AL | exact VIM | exact RV | unfold set_rng; vat_close; exact V | apply set_rng_wf; [exact WF| lia]
           | exact MI | rewrite upd_length; exact BS | exact D0 | rewrite upd_length; exact LN | exact NCn | exact DAM
           | exact DIM
           | exact SEP | lia | lia | lia
           | unfold id in SZVh; eapply A_u32.shz0_munch; [| | | exact BAND| exact SZVh| exact MU]; unfold VSIZE; lia
           | unfold id in SZDh; eapply A_u32.shz_munch; [| | | exact BAND| exact SZDh| exact MU]; lia
           | exact FV | exact FVS0 | exact FD | exact FDS0 |].
    all: intros m' y15 y16 y17; cbn [fillwS] in K; fold x' in K; specialize (K m' y15 y16 y17); cbn [mv_rng set_rng].
    all: destruct (fillwS k (j + 1) x' (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyteS x')))) as [bs' x''] eqn:EF.
    all: rewrite upd_length; intros V' BS' MU' WM' MI'; eapply K; [| exact BS'| | | exact MI'].
    all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
    all: try (eapply munch_trans; [exact MU| exact MU']).
    all: try (eapply wmono_trans; [exact WM| exact WM']).
  Qed.
End FillA.
