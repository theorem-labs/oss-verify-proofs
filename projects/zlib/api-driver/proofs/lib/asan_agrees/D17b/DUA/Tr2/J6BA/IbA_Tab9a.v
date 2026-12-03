(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                + Tab7p: TABLE's order loop over the
   walk's relation. IBMEM across TABLE's state stores (the counters at state + 128 .. 152 that IBMEM does not read, and
   lens[i] through IbMem6a.ibmem_sstore), the loop head's relation (olr, at +0x618), one trip (ol_body on IbA_Tab4a's
   walks; ol_step_a: bits >= 3; ol_step_b: a byte off next first; ol_call: in() with no input), and the loop
   (tab_oloop) against lenlens_while1. ASan's loop reads have and ncode from the state each trip (s11 = &have,
   s4 = &ncode), with their shadow bytes' addresses in s6 / s3 and order[]'s base in s9; left stays in frame 400. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* g-residue's IbA_Type4a tactics: a frame slot; the frame of a store chain (reflexivity before lia) *)
Ltac tb_fs := eapply ib_fslot; [eassumption | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
(*      (        ): lia_nd inline (              / A08 kit step 3); the plain lia stays as the fallback *)
Ltac tb_zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
  first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Ltac tb_mf :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_len := rewrite ?length_Z_to_le_bytes; tb_zl.

Lemma bits3_mod : forall h, 0 <= h -> wrap16 (BITSv h 3) = h mod 2 ^ 3.
Proof.
  intros h Hh. unfold BITSv. change (zmask 3) with (Z.ones 3). rewrite tb_land_wrap32_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

Lemma bset_w_self : forall (b : ibst), bset_w b (b_w b) = b.
Proof. intros [w i o]. reflexivity. Qed.
Lemma bset_w_twice : forall (b : ibst) (x y : iw), bset_w (bset_w b x) y = bset_w b y.
Proof. intros [w i o] x y. reflexivity. Qed.
Lemma b_w_bset : forall (b : ibst) (x : iw), b_w (bset_w b x) = x.
Proof. intros [w i o] x. reflexivity. Qed.

(** one PULLBYTE's values (bits <= 56, so hold + byte << bits stays below 2^64) *)
Lemma pull1_vals : forall w, 0 <= ir_bits (w_r w) <= 56 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 -> 0 < ir_have (w_r w) < 2 ^ 31 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)
  /\ ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8 /\ ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1
  /\ 0 <= ir_hold (w_r (pull1 w)) < 2 ^ ir_bits (w_r (pull1 w)).
Proof.
  intros w Hb Hh Hby Hv.
  assert (P0 : 0 < 2 ^ ir_bits (w_r w)) by (apply Z.pow_pos_nonneg; lia).
  assert (P56 : 2 ^ ir_bits (w_r w) <= 2 ^ 56) by (apply Z.pow_le_mono_r; lia).
  assert (Ph : ir_hold (w_r (pull1 w))
               = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)).
  { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
  assert (Pb : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
    by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
  split; [exact Ph|]. split; [exact Pb|]. split; [exact Pv|].
  rewrite Ph, Pb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section TabMem.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** IBMEM's state block facts across TABLE's stores *)
  Lemma ibarrs_lens : forall (s : inflate_state) (M : word -> option byte) (i x : Z),
    0 < S -> S + 7176 < 2 ^ 63 -> 0 <= i < 320 -> 0 <= x < 65536 -> ibarrs v s M ->
    ibarrs v (iset_lens s (arr_set (is_lens s) i x)) (wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros s M i x HS HS2 Hi Hx (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. cbn [is_lens is_work is_codes is_wnext is_sane iset_lens].
    split; [rewrite arr_len_set; exact L1|]. split; [exact L2|]. split; [exact L3|].
    split.
    { intros j Hj. pose proof (cells_write_cell s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens s)) i x Cl
                                 ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia) j Hj) as Cj.
      cbv beta in Cj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Cj.
      - rewrite arr_get_set_other by lia. exact Cj. }
    split; [apply cells_write_other; [exact Cw | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split; [apply cells_write_other; [exact Cc | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split.
    { intros j Hj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Hx.
      - rewrite arr_get_set_other by lia. exact (B1 j Hj). }
    split; [exact B2|]. split; [exact B3|].
    split; [apply cell_write_other; [exact Cn | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia]|].
    apply cell_write_other; [exact Cs | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                            | rewrite length_Z_to_le_bytes; cbn; lia].
  Qed.

  (* a store into [S + 144, S + 168) (ncode, nlen, ndist, have, next): no ib_sfields cell is there *)
  Lemma sf_wfree : forall (s : inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    ib_sfields v s M -> S + 144 <= a -> a + Z.of_nat (length bs) <= S + 168 -> ib_sfields v s (wbytes M (zw a) bs).
  Proof.
    intros s M a bs SF H1 H2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [apply cell_write_other; [exact Smode | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_zl|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_zl|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [apply cell_write_other; [exact T1 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T2 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T3 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T4 | ..]; tb_zl|].
      intros o Ho. apply cells_write_other; [exact (T5 o Ho) | ..]; tb_zl. }
    apply (ibarrs_wbytes v); [lia | lia | lia | lia | lia | lia | exact Sarrs].
  Qed.

  (* lens[i] = x *)
  Lemma sf_lens : forall (s : inflate_state) (M : word -> option byte) (i x : Z),
    ib_sfields v s M -> 0 <= i < 320 -> 0 <= x < 65536 ->
    ib_sfields v (iset_lens s (arr_set (is_lens s) i x)) (wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros s M i x SF Hi Hx.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields. cbn [is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits
                           is_codes iset_lens].
    split; [apply cell_write_other; [exact Smode | ..]; tb_len|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_len|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_len|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_len|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_len|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_len|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [apply cell_write_other; [exact T1 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T2 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T3 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T4 | ..]; tb_len|].
      intros o Ho. apply cells_write_other; [exact (T5 o Ho) | ..]; tb_len. }
    apply ibarrs_lens; [lia | lia | exact Hi | exact Hx | exact Sarrs].
  Qed.

  (** IBMEM across one store into the state block, for a new walk state whose state block facts are restated *)
  Lemma ibmem_sw1 : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    ib_sfields v (w_s w') (wbytes M (zw a) bs) ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw a) bs).
  Proof.
    intros b w' I0 M a bs HM H1 H2 SF Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_d_ZS v C) as DZS.
    apply (ibmem_sstore v b w' I0 M _ C HM); [intros x Hx; apply wbytes_grows, Hx | | exact SF | | exact Ep | exact En
                                             | exact Eh | exact Ei].
    - intros x X1 X2. apply wbytes_inside; [lia | lia | intros Hx; apply X1; lia].
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      apply cell_write_other; [exact Cm | ..]; tb_zl.
  Qed.

  (* a store into [S + 144, S + 168): the same walk state *)
  Lemma ibmem_sfree_a : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M -> S + 144 <= a -> a + Z.of_nat (length bs) <= S + 168 -> IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs HM H1 H2.
    pose proof (ibmem_sw1 b (b_w b) I0 M a bs HM ltac:(lia) ltac:(lia)
                  (sf_wfree _ _ a bs (ibmem_sf v b I0 M HM) H1 H2) eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_self in H. exact H.
  Qed.

  (** TABLE's four counters in the state: ncode, nlen, ndist, have *)
  Definition tcells (s : inflate_state) (M : word -> option byte) : Prop :=
    cell s6a_segs M (S + 144) 4 (is_ncode s) /\ cell s6a_segs M (S + 148) 4 (is_nlen s)
    /\ cell s6a_segs M (S + 152) 4 (is_ndist s) /\ cell s6a_segs M (S + 156) 4 (is_have s).

  (** one trip's stores: have + 1, then lens[order[have]] = hold & 7 (IbA_Tab4a's memory) *)
  Lemma ol_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw),
    IBMEM v (bset_w bx w) I0 M -> tcells (w_s w) M -> 0 <= is_have (w_s w) < 19 -> 0 <= ir_hold (w_r w) ->
    let M' := wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                     (zw (S + 168 + arr_get order_a (is_have (w_s w)) * 2 ^ 1))
                     (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3)) in
    IBMEM v (bset_w bx (ll1_w w)) I0 M' /\ tcells (w_s (ll1_w w)) M' /\ ib_mframe v M M'.
  Proof.
    intros bx I0 M w HM (T128 & T132 & T136 & T140) Hh Hho M'.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ib_order_range (is_have (w_s w)) Hh) as Ho.
    pose proof (Z.mod_pos_bound (ir_hold (w_r w)) (2 ^ 3) ltac:(lia)) as Hx.
    pose proof (ibmem_sfree_a (bset_w bx w) I0 M (S + 156) (Z_to_le_bytes 4 (is_have (w_s w) + 1)) HM ltac:(lia)
                  ltac:(tb_len)) as HM1.
    pose proof (ibmem_sf v _ _ _ HM1) as SF1. cbn [b_w bset_w] in SF1.
    pose proof (sf_lens (w_s w) _ (arr_get order_a (is_have (w_s w))) (ir_hold (w_r w) mod 2 ^ 3) SF1 ltac:(lia)
                  ltac:(lia)) as SF2.
    assert (EM' : M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                              (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w))))
                              (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))).
    { subst M'. f_equal. f_equal. lia. }
    assert (Es : w_s (ll1_w w) = iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (arr_get order_a (is_have (w_s w)))
                                                         (ir_hold (w_r w) mod 2 ^ 3)))
                                           (wrap32 (is_have (w_s w) + 1))).
    { unfold ll1_w. cbn [w_s]. rewrite bits3_mod by lia. reflexivity. }
    assert (SF3 : ib_sfields v (w_s (ll1_w w))
                    (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                            (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w))))
                            (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))))
      by (rewrite Es; exact SF2).
    pose proof (ibmem_sw1 (bset_w bx w) (ll1_w w) I0 (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                  (S + 168 + 2 * arr_get order_a (is_have (w_s w))) (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))
                  HM1 ltac:(lia) ltac:(tb_len) SF3 eq_refl eq_refl eq_refl eq_refl) as HM2.
    rewrite bset_w_twice in HM2.
    rewrite EM'. split; [exact HM2|]. split.
    - unfold tcells. rewrite Es. cbn [is_ncode is_nlen is_ndist is_have iset_have iset_lens].
      rewrite wrap32_id by lia.
      split; [apply cell_write_other; [apply cell_write_other; [exact T128| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T132| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T136| ..]| ..]; tb_len|].
      apply cell_write_other; [apply cell_write_same; tb_zl | ..]; tb_len.
    - tb_mf.
  Qed.

  (** the next input byte lies in next_in's buffer or the one in() last served, with shz shadow *)
  Lemma tab_in_rng : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> ir_have (w_r (b_w b)) <> 0 ->
    exists P L, rng RNG P L /\ rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)
      /\ 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= I0 + ir_next (w_r (b_w b)) < P + L
      /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= P + L
      /\ L < 2 ^ 31 /\ LayoutA.amem_rng P L /\ (P + L <= bc_NF v + 32 \/ bc_NF v + 40 <= P)
      /\ shz s6a_segs M P L.
  Proof.
    intros b I0 M HM H1.
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    unfold IB_NFR in *.
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hrng).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & ZI & ZN & _).
    destruct Hrng as [Hr | [Hr | Hr]]; [lia | exists (bc_NIN v), (bc_NN v) | exists (bc_INP v), (bc_INN v)].
    - assert (L0 : 0 < bc_NN v) by lia.
      pose proof (ptw_iv (bc_NIN v) (bc_NN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sN v C y Hy)))) as D.
      assert (T : bc_NIN v + bc_NN v <= 2 ^ 47) by (clear - Am_n L0 NI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia).
      split; [exact (fp_nin v RNG FP L0)|]. split; [exact (fp_shNIN v RNG FP L0)|].
      repeat split; try lia; [exact Am_n | exact (ZN L0)].
    - assert (L0 : 0 < bc_INN v) by lia.
      pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as D.
      assert (T : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
      split; [exact (fp_inp v RNG FP L0)|]. split; [exact (fp_shINP v RNG FP L0)|].
      repeat split; try lia; [exact Am_I | exact (ZI L0)].
  Qed.
  (** the arm's frame temporaries kept to the end: the shadow addresses of nlen and ndist (+0x554 stores them, the CODES
      return and CODELENS read them), and the entry's s9 = (S + 108) >> 3 at frame 176 (+0x430; the end reloads it) *)
  (* zlib 1.4 (                       , IbA_Tab1a / Tab2a): nlen's shadow address is at frame 32 (`sd a6,32(s1)` at
     + 0x5ac; 1.3.1: frame 384), ndist's at frame 88 (+ 0x548), and the arm spills s4 = (S + 108) >> 3 to frame 240
     (+ 0x410; 1.3.1: frame 344) *)
  Definition tfr (M : word -> option byte) : Prop :=
    cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) /\ cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3).

  Lemma tfr_w : forall (M : word -> option byte) (a : Z) (bs : list byte),
    tfr M -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat (length bs) <= FA + 32 \/ FA + 40 <= a) /\ (a + Z.of_nat (length bs) <= FA + 88 \/ FA + 96 <= a)
    /\ (a + Z.of_nat (length bs) <= FA + 240 \/ FA + 248 <= a) -> tfr (wbytes M (zw a) bs).
  Proof.
    intros M a bs (T80 & T72 & T176) H1 H2 (H3 & H4 & H5).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    split; [|split]; apply cell_write_other; first [eassumption | tb_zl].
  Qed.

  (** the loop head's relation (+0x618): s3 / s6 = the shadow addresses of ncode / have, s9 = order[]'s base, s11 =
      &have, s4 = &ncode (IBFIX); left in frame 400 *)
  (* zlib 1.4 (                       ): the locals over IbA_Tab8a's IBVARS3 with put in its frame slot FA + 296
     (IbA_Tab1a's spill; TABLE's walks write a2), and s4 = (S + 108) >> 3 kept from the arm (1.3.1: s4 = &have) *)
  Definition olr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ getr R 24 = zw ((S + 144) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw IB_ORDER /\ getr R 20 = zw (Z.shiftr (S + 108) 3)
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* the loop's exit (+0xa88): a1 = have = ncode, s9 = order[]'s base *)
  Definition olx (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ is_have (w_s (b_w bx)) = is_ncode (w_s (b_w bx)) /\ 1 <= is_ncode (w_s (b_w bx)) <= 19
    /\ getr R 11 = zw (is_have (w_s (b_w bx))) /\ getr R 26 = zw IB_ORDER
    /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (Z.shiftr (S + 108) 3)
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* in() is called from the loop (ra = +0x634): nothing unread, fewer than 3 bits *)
  Definition oll (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ ir_have (w_r (b_w bx)) = 0 /\ 0 <= ir_bits (w_r (b_w bx)) <= 2
    /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ getr R 27 = zw (ir_hold (w_r (b_w bx))) /\ getr R 18 = zw (ir_bits (w_r (b_w bx)))
    /\ getr R 10 = zw (bc_CP v) /\ getr R 11 = zw (bc_NF v + 32) /\ getr R 1 = zw tab_OR
    /\ getr R 24 = zw ((S + 144) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw IB_ORDER /\ getr R 20 = zw (Z.shiftr (S + 108) 3).

  (** the body (+0x670, bits >= 3): have + 1, lens[order[have]] = BITS(3), 3 bits dropped; back to the head or out *)
  Lemma ol_body : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> 3 <= ir_bits (w_r (b_w bx)) ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_OB) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) -> olr (bset_w bx (ll1_w (b_w bx))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) -> olx (bset_w bx (ll1_w (b_w bx))) I0 R1 M1).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin) B3.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_o_S v C) as OS. unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof HT as (T128 & T132 & T136 & T140).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & ZO & _).
    pose proof (bm_rod _ _ _ _ HM) as RC.
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (P64 : 2 ^ ir_bits (w_r (b_w bx)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    destruct (ol_mem bx I0 M (b_w bx) HMw HT ltac:(lia) ltac:(lia)) as (HM1 & HT1 & MF1).
    (* the trip's model state *)
    assert (Lh : is_have (w_s (ll1_w (b_w bx))) = is_have (w_s (b_w bx)) + 1)
      by (unfold ll1_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    assert (Lnc : is_ncode (w_s (ll1_w (b_w bx))) = is_ncode (w_s (b_w bx))) by reflexivity.
    assert (Lhold : ir_hold (w_r (ll1_w (b_w bx))) = ir_hold (w_r (b_w bx)) / 2 ^ 3)
      by (unfold ll1_w; cbn [w_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (ll1_w (b_w bx))) = ir_bits (w_r (b_w bx)) - 3)
      by (unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Lhv : ir_have (w_r (ll1_w (b_w bx))) = ir_have (w_r (b_w bx))) by reflexivity.
    assert (Lnx : ir_next (w_r (ll1_w (b_w bx))) = ir_next (w_r (b_w bx))) by reflexivity.
    assert (Lin : ic_input (w_c (ll1_w (b_w bx))) = ic_input (w_c (b_w bx))) by reflexivity.
    assert (Ll : ir_left (w_r (ll1_w (b_w bx))) = ir_left (w_r (b_w bx))) by reflexivity.
    assert (Hho1 : 0 <= ir_hold (w_r (b_w bx)) / 2 ^ 3 < 2 ^ (ir_bits (w_r (b_w bx)) - 3)).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. replace (3 + (ir_bits (w_r (b_w bx)) - 3)) with (ir_bits (w_r (b_w bx))) by lia.
      lia. }
    assert (Hin1 : forall j, 0 <= j < ir_have (w_r (ll1_w (b_w bx))) ->
              0 <= arr_get (ic_input (w_c (ll1_w (b_w bx)))) (ir_next (w_r (ll1_w (b_w bx))) + j) < 256).
    { intros j Hj. rewrite Lin, Lnx. apply Hin. rewrite <- Lhv. exact Hj. }
    assert (CL1 : cell s6a_segs (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                                        (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                                        (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))
                       (FA + 392) 8 (ir_left (w_r (ll1_w (b_w bx))))).
    { rewrite Ll. pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..]; tb_len. }
    assert (CP1 : cell s6a_segs (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                                        (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                                        (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))
                       (FA + 296) 8 (bc_W v + ir_put (w_r (ll1_w (b_w bx))))).
    { change (ir_put (w_r (ll1_w (b_w bx)))) with (ir_put (w_r (b_w bx))).
      pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply cell_write_other; [apply cell_write_other; [exact CP296 | ..] | ..]; tb_len. }
    assert (TF1 : tfr (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                              (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                              (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))).
    { pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply tfr_w; [apply tfr_w; [exact TF | tb_len ..] | tb_len ..]. }
    destruct (Z_lt_le_dec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
    - destruct (tab_ob_loop M R FA S (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx))) (is_have (w_s (b_w bx)))
                  (is_ncode (w_s (b_w bx))) F9 V18 G19 ltac:(tb_fs) G22 F24 G25 V26 ltac:(tb_fs) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DS Am_S Am_or ZS ZO RC T140 T128 C440 WS WL RNG FpF FpS FpSs FpO FpOs Lt)
        as (R1 & MS1 & R1_26 & R1_18 & R1_11 & FR1).
      exists R1. eexists. exists tab_O. split; [exact MS1|].
      split; [rewrite (proj2 (Z.ltb_lt _ _) Lt); reflexivity|]. split; [exact MF1|].
      split; [|intros E; lia].
      intros _. unfold olr. cbn [b_w bset_w].
      split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Lhold, Lbits, Lhv; split; [exact R1_26|];
              split; [exact R1_18 | rewrite FR1 by reflexivity; exact V21]|].
      split; [exact HT1|]. split; [exact CL1|]. split; [exact TF1|]. split; [rewrite Ll; exact Hlf|].
      split; [exact CP1|].
      split; [rewrite FR1 by reflexivity; exact G19|]. split; [rewrite FR1 by reflexivity; exact G22|].
      split; [rewrite FR1 by reflexivity; exact G25|]. split; [rewrite FR1 by reflexivity; exact G27|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho1 | exact Hin1].
    - assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
      destruct (tab_ob_exit M R FA S (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx))) (is_have (w_s (b_w bx)))
                  (is_ncode (w_s (b_w bx))) F9 V18 G19 ltac:(tb_fs) G22 F24 G25 V26 ltac:(tb_fs) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DS Am_S Am_or ZS ZO RC T140 T128 C440 WS WL RNG FpF FpS FpSs FpO FpOs Ge)
        as (R1 & MS1 & R1_26 & R1_18 & R1_11 & FR1).
      exists R1. eexists. exists tab_X. split; [exact MS1|].
      split; [rewrite (proj2 (Z.ltb_ge _ _) Ge); reflexivity|]. split; [exact MF1|].
      split; [intros E; lia|].
      intros _. unfold olx. cbn [b_w bset_w].
      split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Lhold, Lbits, Lhv; split; [exact R1_26|];
              split; [exact R1_18 | rewrite FR1 by reflexivity; exact V21]|].
      split; [exact HT1|]. split; [exact CL1|]. split; [exact TF1|]. split; [rewrite Ll; exact Hlf|].
      split; [exact CP1|].
      rewrite Lh, Lnc. split; [lia|]. split; [lia|].
      split; [exact R1_11|]. split; [rewrite FR1 by reflexivity; exact G25|].
      split; [rewrite FR1 by reflexivity; exact G22|]. split; [rewrite FR1 by reflexivity; exact G27|].
      rewrite Lhold, Lbits. split; [lia|]. split; [exact Hho1 | exact Hin1].
  Qed.

  (** bits >= 3: the trip, no byte taken *)
  Lemma ol_step_a : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> 3 <= ir_bits (w_r (b_w bx)) ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) -> olr (bset_w bx (ll1_w (b_w bx))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) -> olx (bset_w bx (ll1_w (b_w bx))) I0 R1 M1).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HO B3.
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    pose proof HV as (V26 & V18 & V21).
    destruct (tab_o_skip RNG M R (ir_bits (w_r (b_w bx))) V18 ltac:(lia)) as (R0 & MS0 & FR0).
    assert (HO0 : olr bx I0 R0 M).
    { unfold olr. split; [exact HM|]. split; [unfold IBFIX; rewrite !FR0 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite !FR0 by reflexivity; exact HV|].
      split; [exact HT|]. split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|].
      rewrite !FR0 by reflexivity. repeat (split; [assumption|]). exact Hin. }
    destruct (ol_body bx I0 R0 M HO0 B3) as (R1 & M1 & pc & MS1 & Epc & MF1 & Pr & Px).
    exists R1, M1, pc. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]. split; [exact Epc|].
    split; [exact MF1|]. split; [exact Pr | exact Px].
  Qed.

  (** bits < 3 with input: one byte off next (+0x640), then the trip *)
  Lemma ol_step_b : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) <> 0 ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) ->
          olr (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) ->
          olx (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HO B3 H1.
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. unfold IB_SAVE, IB_NFR in *.
    assert (DSN : S + 7176 <= bc_NF v \/ bc_NF v + 64 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (bc_NF v <= x < bc_NF v + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 (bc_NF v) 64 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof HT as (T128 & T132 & T136 & T140).
    destruct (tab_in_rng bx I0 M HM H1) as (P & L & FpP & FpPs & HP & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
    assert (Hh31 : ir_have (w_r (b_w bx)) < 2 ^ 31) by lia.
    pose proof (bm_in _ _ _ _ HM) as Min. pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
    rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
    assert (WN : forall y : word, bc_NF v + 32 <= bv_unsigned y < bc_NF v + 40 -> M y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
    destruct (tab_o_byte M R (bc_NF v) (I0 + ir_next (w_r (b_w bx))) (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx)))
                (arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)))) P L
                F23 F24 V26 V18 ltac:(lia) Hho ltac:(lia) Hby HP HL HPL Hx AmP Am_N DPN Zp (bm_next _ _ _ _ HM) Cby WN
                RNG FpN FpP FpPs (ir_have (w_r (b_w bx))) V21 ltac:(lia))
      as (R0 & MS0 & R0_26 & R0_18 & R0_21 & FR0).
    destruct (pull1_vals (b_w bx) ltac:(lia) Hho Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
    pose proof (ibmem_pull1 v C bx I0 M HM ltac:(lia)) as HMp.
    assert (HOp : olr (bset_w bx (pull1 (b_w bx))) I0 R0
                    (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w bx)) + 1)))).
    { unfold olr. rewrite b_w_bset.
      change (w_s (pull1 (b_w bx))) with (w_s (b_w bx)).
      change (ir_left (w_r (pull1 (b_w bx)))) with (ir_left (w_r (b_w bx))).
      split; [exact HMp|]. split; [unfold IBFIX; rewrite !FR0 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Ph, Pb, Pv; split; [exact R0_26|]; split; [exact R0_18 | exact R0_21]|].
      split.
      { unfold tcells.
        split; [apply cell_write_other; [exact T128 | ..]; tb_len|].
        split; [apply cell_write_other; [exact T132 | ..]; tb_len|].
        split; [apply cell_write_other; [exact T136 | ..]; tb_len|].
        apply cell_write_other; [exact T140 | ..]; tb_len. }
      split; [apply cell_write_other; [exact CL | ..]; tb_len|]. split; [apply tfr_w; [exact TF | tb_len ..]|]. split; [exact Hlf|].
      split; [change (ir_put (w_r (pull1 (b_w bx)))) with (ir_put (w_r (b_w bx)));
              apply cell_write_other; [exact CP296 | ..]; tb_len|].
      split; [rewrite FR0 by reflexivity; exact G19|]. split; [rewrite FR0 by reflexivity; exact G22|].
      split; [rewrite FR0 by reflexivity; exact G25|]. split; [rewrite FR0 by reflexivity; exact G27|].
      split; [exact Hh|]. split; [exact Hnc|]. split; [rewrite Pb; lia|]. split; [exact Ph2|].
      intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r (b_w bx)) + 1 + j) with (ir_next (w_r (b_w bx)) + (1 + j)) by lia. apply Hin. lia. }
    destruct (ol_body _ I0 R0 _ HOp ltac:(rewrite b_w_bset, Pb; lia)) as (R1 & M1 & pc & MS1 & Epc & MF1 & Pr & Px).
    rewrite !b_w_bset, !bset_w_twice in Pr, Px. rewrite b_w_bset in Epc.
    change (w_s (pull1 (b_w bx))) with (w_s (b_w bx)) in Epc, Pr, Px.
    exists R1, M1, pc. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]. split; [exact Epc|].
    split; [eapply (ib_mframe_trans v); [| exact MF1]; tb_mf|]. split; [exact Pr | exact Px].
  Qed.

  (** bits < 3 and no input: up to in() *)
  Lemma ol_call : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M s6a_rom)
      /\ oll bx I0 R1 M.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin) B3 H0.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (N47 : bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    rewrite H0 in V21.
    destruct (tab_o_call RNG M R FA (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w bx))) F9 F23 V18 V21 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(tb_fs) ltac:(tb_fs) FpF) as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
    exists R1. split; [exact MS|].
    unfold oll. split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
    split; [exact HT|]. split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|]. split; [exact CP296|].
    split; [lia|]. split; [lia|].
    split; [exact H0|]. split; [lia|]. split; [exact Hho|].
    split; [rewrite FR1 by reflexivity; exact V26|]. split; [rewrite FR1 by reflexivity; exact V18|].
    split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_1|].
    split; [rewrite FR1 by reflexivity; exact G19|]. split; [rewrite FR1 by reflexivity; exact G22|].
    split; [rewrite FR1 by reflexivity; exact G25 | rewrite FR1 by reflexivity; exact G27].
  Qed.

  (** the loop *)
  Lemma tab_oloop : forall (k : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> is_ncode (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k ->
    match lenlens_while1 k (b_w bx) with
    | ARun _ w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw tab_X) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ olx (bset_w bx w1) I0 R1 M1
    | ALeave w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ oll (bset_w bx w1) I0 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    induction k as [|k IH]; intros bx I0 R M HO Hk.
    { exfalso. destruct HO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hh & _). cbn in Hk. lia. }
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    assert (Hlt : (is_have (w_s (b_w bx)) <? is_ncode (w_s (b_w bx))) = true) by (apply Z.ltb_lt; lia).
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w bx))) 3) as [B3|B3].
    - destruct (Z.eq_dec (ir_have (w_r (b_w bx))) 0) as [H0|H1].
      + (* in() *)
        rewrite (ll1_leave0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_leave (b_w bx) ltac:(lia) H0)).
        destruct (ol_call bx I0 R M HO B3 H0) as (R1 & MS & HL).
        exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. rewrite bset_w_self. exact HL.
      + (* a byte, then the trip *)
        rewrite (ll1_trip0 k (b_w bx) (pull1 (b_w bx)) Hlt (tb_needbits3_pull (b_w bx) ltac:(lia) H1)).
        destruct (ol_step_b bx I0 R M HO B3 H1) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
        destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
        * subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
          cbn [b_w bset_w] in IH.
          assert (Hk' : is_ncode (w_s (ll1_w (pull1 (b_w bx)))) - is_have (w_s (ll1_w (pull1 (b_w bx)))) <= Z.of_nat k).
          { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          specialize (IH Hk').
          destruct (lenlens_while1 k (ll1_w (pull1 (b_w bx)))) as [[] w2 | w2 | rc w2]; [| | exact IH].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
             split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HX.
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
             split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HL.
        * assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
          subst pc.
          assert (Ex : lenlens_while1 k (ll1_w (pull1 (b_w bx))) = ARun tt (ll1_w (pull1 (b_w bx)))).
          { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
            unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
    - (* bits >= 3: the trip *)
      rewrite (ll1_trip0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_noop (b_w bx) B3)).
      destruct (ol_step_a bx I0 R M HO B3) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
      destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
      + subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
        cbn [b_w bset_w] in IH.
        assert (Hk' : is_ncode (w_s (ll1_w (b_w bx))) - is_have (w_s (ll1_w (b_w bx))) <= Z.of_nat k).
        { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        specialize (IH Hk').
        destruct (lenlens_while1 k (ll1_w (b_w bx))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
          split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HX.
        * destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
          split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HL.
      + assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
        subst pc.
        assert (Ex : lenlens_while1 k (ll1_w (b_w bx)) = ARun tt (ll1_w (b_w bx))).
        { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
          unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
  Qed.
End TabMem.
End FXG.
