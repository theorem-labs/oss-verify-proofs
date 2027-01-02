(*         (the RDI API posts, the third seat:           item 1,                split;             's RDI text ZdRdiDefU
   r2 380e5d91 and its rows ZdRdiStmtU 68bde051): the model state deflateTune, deflatePrime and deflateParams' switch
   leave satisfies [ZdRdiDefU.dsk_rdi]. Model-level, image free; U and P share these. DI's coverage clause is never
   opened by name: dinvR is passed through as a whole (            's ZdRdiTuneU.dinvR_tune), so        's part A1
   (the ghost slack inside di_syms) leaves this text unchanged. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInv DeflateInvKeep DeflateDeqLz AdlerModel Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiTuneU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiPrimeU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdPrimeU.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** deflateTune: RDI_TUNE *)
(* ===================================================================== *)

Local Notation dtune := ZdRdiTuneU.dtune.

Lemma dwf_tune : forall s good lazy nice chain, RefDeflateRel.dwf s -> RefDeflateRel.dwf (dtune s good lazy nice chain).
Proof. intros s good lazy nice chain W. destruct s; destruct W; constructor; assumption. Qed.

(* the four written fields carry the r17b ranges into cf_table; every other dcfg field is untouched *)
Lemma dcfg_tune : forall s good lazy nice chain, DeflateInv.dcfg s ->
  DeflateInv.cfg_okt good lazy nice chain (ds_level s) -> 0 <= good < 2 ^ 32 -> 0 <= lazy < 2 ^ 32 -> 0 <= chain < 2 ^ 32 ->
  DeflateInv.dcfg (dtune s good lazy nice chain).
Proof.
  intros s good lazy nice chain C OK Hg Hl Hc.
  destruct (ZdRdiTuneU.tune_written s good lazy nice chain Hg Hl Hc) as (E1 & E2 & E3 & E4).
  assert (EL : ds_level (dtune s good lazy nice chain) = ds_level s) by (destruct s; reflexivity).
  assert (T : DeflateInv.cfg_ok (dtune s good lazy nice chain))
    by (unfold DeflateInv.cfg_ok; rewrite E1, E2, E3, E4, EL; exact OK).
  clear E1 E2 E3 E4 EL. destruct s; destruct C; constructor; assumption.
Qed.

Lemma zin_tune : forall s good lazy nice chain,
  DeflateInv.zin (dtune s good lazy nice chain) = dtune (DeflateInv.zin s) good lazy nice chain.
Proof. intros [] good lazy nice chain. reflexivity. Qed.

Lemma DI_tune : forall s good lazy nice chain, DeflateInv.DI s ->
  DeflateInv.cfg_okt good lazy nice chain (ds_level s) -> 0 <= good < 2 ^ 32 -> 0 <= lazy < 2 ^ 32 -> 0 <= chain < 2 ^ 32 ->
  DeflateInv.DI (dtune s good lazy nice chain).
Proof.
  intros s good lazy nice chain [C I] OK Hg Hl Hc. split; [exact (dcfg_tune s good lazy nice chain C OK Hg Hl Hc)|].
  rewrite zin_tune. exact (ZdRdiTuneU.dinvR_tune 3 0 true _ good lazy nice chain I).
Qed.

(* the header normalization commutes with the four tuning stores *)
Lemma r_hn_tune : forall s good lazy nice chain,
  ZdRdiDefU.r_hn (dtune s good lazy nice chain) = dtune (ZdRdiDefU.r_hn s) good lazy nice chain.
Proof.
  intros s good lazy nice chain.
  assert (E : ZdRdiDefU.r_hz (dtune s good lazy nice chain) = ZdRdiDefU.r_hz s) by (destruct s; reflexivity).
  unfold ZdRdiDefU.r_hn. rewrite E. destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity.
Qed.

Lemma r_DIG_tune : forall s good lazy nice chain, ZdRdiDefU.r_DIG s ->
  DeflateInv.cfg_okt good lazy nice chain (ds_level s) -> 0 <= good < 2 ^ 32 -> 0 <= lazy < 2 ^ 32 -> 0 <= chain < 2 ^ 32 ->
  ZdRdiDefU.r_DIG (dtune s good lazy nice chain).
Proof.
  intros s good lazy nice chain (D & R) OK Hg Hl Hc.
  assert (EL : ds_level (ZdRdiDefU.r_hn s) = ds_level s).
  { unfold ZdRdiDefU.r_hn. destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity. }
  split; [rewrite r_hn_tune; apply DI_tune; [exact D | rewrite EL; exact OK | exact Hg | exact Hl | exact Hc]|].
  destruct s. exact R.
Qed.

Theorem rdi_tune : ZdRdiStmtU.RDI_TUNE.
Proof.
  intros ds z good lazy nice chain R4 RD G1 G2 G3 G4 OK.
  destruct (deflateTune_m ds good lazy nice chain) as [s' rc] eqn:E. cbn [fst].
  destruct (ZdRdiTuneU.tune_cases ds good lazy nice chain s' rc E) as [(CK & _ & ->) | (_ & _ & ->)]; [|exact RD].
  assert (Hg : 0 <= good < 2 ^ 32) by lia. assert (Hl : 0 <= lazy < 2 ^ 32) by lia. assert (Hc : 0 <= chain < 2 ^ 32) by lia.
  destruct RD as (DW & D0 & DG & HW & AD & LF).
  assert (EG : ds_gzhead (dtune ds good lazy nice chain) = ds_gzhead ds) by (destruct ds; reflexivity).
  unfold ZdRdiDefU.dsk_rdi. rewrite EG.
  split; [intros G; exact (dwf_tune ds good lazy nice chain (DW G))|].
  split; [intros G; exact (DI_tune ds good lazy nice chain (D0 G) OK Hg Hl Hc)|].
  split.
  { intros G. destruct (DG G) as (RG & ST & WR).
    split; [exact (r_DIG_tune ds good lazy nice chain RG OK Hg Hl Hc)|]. destruct ds. split; [exact ST | exact WR]. }
  destruct ds. split; [exact HW|]. split; [exact AD| exact LF].
Qed.

(* ===================================================================== *)
(** ** deflatePrime: RDI_PRIME *)
(* ===================================================================== *)

Local Notation set4 s b v p pb :=
  (set_pending_buf (set_pending (set_bi_valid (set_bi_buf s b) v) p) pb).

(* every trip ends in _tr_flush_bits, which leaves fewer than 8 bits *)
Lemma flush_lt8 : forall s, 0 <= ds_bi_valid s <= 16 -> ds_bi_valid (tr_flush_bits s) < 8.
Proof.
  intros s H. destruct (ZdPrimeU.flush_cases s) as [(E & ->)|[(E & ->)|[(E & ->)|E]]];
    [cbn [ds_bi_valid set_bi_valid]; lia | cbn [ds_bi_valid set_bi_valid]; lia | lia | lia].
Qed.

Lemma mid_range : forall s bits value, 0 <= bits -> 0 <= ds_bi_valid s <= 16 ->
  0 <= ds_bi_valid (ZdPrimeU.dp_mid s bits value) <= 16.
Proof.
  intros s bits value B BV. destruct (ZdPrimeU.dp_put_range s bits BV B) as (PR1 & PR2). unfold Buf_size in PR1.
  cbn [ds_bi_valid ZdPrimeU.dp_mid set_bi_valid]. lia.
Qed.

Lemma mid_buf : forall s bits value, 0 <= ds_bi_buf s < 2 ^ 16 -> 0 <= ds_bi_buf (ZdPrimeU.dp_mid s bits value) < 2 ^ 16.
Proof.
  intros s bits value BB. cbn [ds_bi_buf ZdPrimeU.dp_mid set_bi_valid set_bi_buf]. apply ZdPrimeU.lor16; [lia|].
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma loop_lt8 : forall f s bits value, 0 <= bits -> 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  ds_bi_valid (deflatePrime_loop (S f) s bits value) < 8.
Proof.
  induction f as [|f IH]; intros s bits value B BV BB; rewrite ZdPrimeU.dp_loop_S.
  - destruct (_ =? 0); cbn [deflatePrime_loop]; unfold ZdPrimeU.dp_step; apply flush_lt8, mid_range; assumption.
  - destruct (_ =? 0); [unfold ZdPrimeU.dp_step; apply flush_lt8, mid_range; assumption|].
    destruct (ZdRdiPrimeU.prime_step_post s bits value BV BB B) as (V1 & B1 & _).
    destruct (ZdPrimeU.dp_put_range s bits BV B) as (_ & PR2).
    apply IH; [lia | exact V1 | exact B1].
Qed.

(* the pending buffer keeps its length and its byte cells through the loop *)
Lemma loop_buf : forall f s bits value, 0 <= bits -> 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  DeflateInvKeep.u8a (ds_pending_buf s) ->
  arr_len (ds_pending_buf (deflatePrime_loop f s bits value)) = arr_len (ds_pending_buf s)
  /\ DeflateInvKeep.u8a (ds_pending_buf (deflatePrime_loop f s bits value)).
Proof.
  induction f as [|f IH]; intros s bits value B BV BB U; [split; [reflexivity | exact U]|]. rewrite ZdPrimeU.dp_loop_S.
  pose proof (mid_range s bits value B BV) as MV. pose proof (mid_buf s bits value BB) as MB.
  destruct (ZdPrimeU.flush_inv (ZdPrimeU.dp_mid s bits value) MV MB)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN
        & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & UF).
  assert (L1 : arr_len (ds_pending_buf (ZdPrimeU.dp_step s bits value)) = arr_len (ds_pending_buf s))
    by (unfold ZdPrimeU.dp_step; rewrite LEN; reflexivity).
  assert (U1 : DeflateInvKeep.u8a (ds_pending_buf (ZdPrimeU.dp_step s bits value)))
    by (unfold ZdPrimeU.dp_step; exact (UF U)).
  destruct (_ =? 0); [split; [exact L1 | exact U1]|].
  destruct (ZdRdiPrimeU.prime_step_post s bits value BV BB B) as (V1 & B1 & _).
  destruct (ZdPrimeU.dp_put_range s bits BV B) as (_ & PR2).
  destruct (IH (ZdPrimeU.dp_step s bits value) (bits - ZdPrimeU.dp_put s bits) (Z.shiftr value (ZdPrimeU.dp_put s bits))
              ltac:(lia) V1 B1 U1) as (L2 & U2).
  split; [rewrite L2; exact L1 | exact U2].
Qed.

(* the loop writes the four fields and nothing else *)
Lemma prime_shape : forall s s', ZdRdiPrimeU.prime_rest s' = ZdRdiPrimeU.prime_rest s ->
  s' = set4 s (ds_bi_buf s') (ds_bi_valid s') (ds_pending s') (ds_pending_buf s').
Proof. intros [] [] E. unfold ZdRdiPrimeU.prime_rest in E. cbn in E. injection E. intros. subst. reflexivity. Qed.

Lemma zin_set4 : forall s b v p pb, DeflateInv.zin (set4 s b v p pb) = set4 (DeflateInv.zin s) b v p pb.
Proof. intros [] b v p pb. reflexivity. Qed.

(* at INIT / GZIP the header normalization is a status / gzhead store (no bits cleared) *)
Lemma r_hz_init : forall s, ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE -> ZdRdiDefU.r_hz s = false.
Proof.
  intros s ST. unfold ZdRdiDefU.r_hz, ZdRdiDefU.r_hdr4.
  destruct ST as [E|E]; rewrite E; cbn; rewrite Bool.andb_false_r; reflexivity.
Qed.

(* the bit buffer, the pending window and the pending cells, from DI *)
Lemma pre_of_DI : forall s, DeflateInv.DI s -> ds_pending s = 0 ->
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16 /\ ds_pending_out s = 0 /\ DeflateInvKeep.u8a (ds_pending_buf s).
Proof.
  intros s [_ I] P0.
  pose proof (DeflateInv.di_bv _ _ _ _ I) as A. pose proof (DeflateInv.di_bb _ _ _ _ I) as B.
  pose proof (DeflateInv.di_po0 _ _ _ _ I) as C. pose proof (DeflateInv.di_cty _ _ _ _ I) as D.
  destruct s. destruct D as [_ _ _ _ _ _ _ _ PBu _ _ _ _].
  split; [exact A|]. split; [exact B|]. split; [exact (C P0) | exact PBu].
Qed.

(* DI with the four fields rewritten at INIT / GZIP (no symbols, nothing pending before) *)
Lemma DI_set4 : forall s b v p pb, DeflateInv.DI s ->
  (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE) -> ds_pending s = 0 ->
  0 <= v < 8 -> 0 <= b < 2 ^ 16 -> 0 <= p -> 8 * p + v <= 8 * (ds_lit_bufsize s * 4) ->
  arr_len pb = arr_len (ds_pending_buf s) -> DeflateInvKeep.u8a pb ->
  DeflateInv.DI (set4 s b v p pb).
Proof.
  intros s b v p pb [C I] ST P0 HV HB HP HPOP HL HU. split.
  (* the state is destructed first (every projection then reduces to a variable); each field is given by name, so no
     tactic searches the context *)
  - destruct s.
    destruct C as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27].
    eapply DeflateInv.MkDCFG;
      [ exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7 | exact c8 | exact c9 | exact c10
      | exact c11 | exact c12 | exact c13 | exact c14 | exact c15 | exact c16 | exact c17 | exact c18 | exact c19
      | cbn in HL, c20 |- *; rewrite HL; exact c20
      | exact c21 | exact c22 | exact c23 | exact c24 | exact c25 | exact c26 | exact c27 ].
  - rewrite zin_set4.
    assert (ST' : ds_status (DeflateInv.zin s) = INIT_STATE \/ ds_status (DeflateInv.zin s) = GZIP_STATE)
      by (destruct s; exact ST).
    assert (P0' : ds_pending (DeflateInv.zin s) = 0) by (destruct s; exact P0).
    assert (HPOP' : 8 * p + v <= 8 * (ds_lit_bufsize (DeflateInv.zin s) * 4)) by (destruct s; exact HPOP).
    clear ST P0 HPOP HL. set (t := DeflateInv.zin s) in *. clearbody t.
    assert (SN : ds_sym_next t = 0) by (destruct (DeflateInv.di_init _ _ _ _ I ST') as (_ & _ & E); exact E).
    assert (PO : ds_pending_out t = 0) by (exact (DeflateInv.di_po0 _ _ _ _ I P0')).
    destruct t.
    destruct I as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
                   H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41].
    cbn in PO, SN, HPOP'.
    (*             speed (    ): the constructor and each of its 41 premises as separate sentences, same tactics, same order
       (z14: one sentence, 164 s u) *)
    eapply (DeflateInv.MkDINV 3 0 true).
    1: (* di_cty: the pending buffer's cells *)
       (destruct H1 as [k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13];
        eapply DeflateInvKeep.CTY;
          [ exact k1 | exact k2 | exact k3 | exact k4 | exact k5 | exact k6 | exact k7 | exact k8 | exact HU
          | exact k10 | exact k11 | exact k12 | exact k13 ]).
    1: exact H2. 1: exact H3. 1: exact H4. 1: exact H5. 1: exact H6. 1: exact H7. 1: exact H8. 1: exact H9. 1: exact H10.
    1: exact H11. 1: exact H12. 1: exact H13. 1: exact H14. 1: exact H15. 1: exact H16. 1: exact H17. 1: exact H18.
    1: exact H19. 1: exact H20. 1: exact H21.
    1: (* di_syms: no symbols at INIT / GZIP, so the buffer's cells are not read; the coverage clause passes whole *)
       (destruct H22 as (syms & DS & COV); exists syms; split; [| exact COV];
        destruct DS as [SYN SYV SYD SYB SYL SYDD SYBB SYO SYS]; eapply (DeflateInv.MkDSYMS syms);
          [ exact SYN | exact SYV | exact SYD
          | intros i d lc Hn; exfalso; destruct syms as [|x syms]; [destruct i; discriminate Hn|];
            cbn in SYN; rewrite SN in SYN; cbn in SYN; discriminate SYN
          | exact SYL | exact SYDD | exact SYBB | exact SYO | exact SYS ]).
    1: exact H23.
    (* the four lia premises see only the four set4 fields' facts (z14 / g9: 8.9 / 148 / 3.7 / 9.2 s u over the whole
       context); the full-context lia stays as the fallback *)
    1: (cbn; first [ (clear - HV HB HP HPOP' PO SN; lia) | lia ]).
    1: (cbn; exact HB).
    1: (cbn; exact HP).
    1: exact H27.
    1: (cbn; first [ (clear - HV HB HP HPOP' PO SN; lia) | lia ]).
    1: (cbn; intros _; exact PO).
    1: (cbn; intros _; first [ (clear - HV HB HP HPOP' PO SN; lia) | lia ]).
    1: exact H31. 1: exact H32.
    1: (unfold DeflateInv.init_ok; cbn; intros Hs; destruct (H33 Hs) as (_ & W & E);
        split; [first [ (clear - HV HB HP HPOP' PO SN W E; lia) | lia ]|];
        split; [exact W | exact E]).
    1: exact H34. 1: exact H35. 1: exact H36. 1: exact H37. 1: exact H38. 1: exact H39. 1: exact H40.
    1: (cbn; intros _; exact SN).
Qed.

Lemma dwf_set4 : forall s b v p pb, RefDeflateRel.dwf s -> arr_len pb = arr_len (ds_pending_buf s) ->
  RefDeflateRel.dwf (set4 s b v p pb).
Proof.
  intros s b v p pb W HL. destruct s.
  destruct W as [f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
                 f30 f31 f32 f33 f34 f35 f36 f37].
  eapply RefDeflateRel.DWF;
    [ exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8 | exact f9 | exact f10
    | exact f11 | exact f12 | exact f13 | exact f14 | exact f15 | exact f16 | exact f17 | exact f18 | exact f19
    | cbn in HL, f20 |- *; rewrite HL; exact f20
    | exact f21 | exact f22 | exact f23 | exact f24 | exact f25 | exact f26 | exact f27 | exact f28 | exact f29
    | exact f30 | exact f31 | exact f32 | exact f33 | exact f34 | exact f35 | exact f36 | exact f37 ].
Qed.

(* zlib 1.4 (                 ): the 1.3.1 row, its statement inline (ZdRdiStmtU.RDI_PRIME names the 1.4 row now);
   the 1.4 row [rdi_prime] below follows from it *)
Theorem rdi_prime131 :
  forall (ds : deflate_state) (z : zstrm) (bits value : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (deflateStateCheck ds = false -> ds_pending ds = 0) ->
    (deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    ZdRdiDefU.dsk_rdi (fst (deflatePrime_m ds bits value)) z.
Proof.
  intros ds z bits value R4 RD G1 G2 GP GS.
  destruct (deflatePrime_m ds bits value) as [s' rc] eqn:E. cbn [fst].
  destruct (ZdRdiPrimeU.prime_cases ds bits value s' rc E) as [(CK & BR & ROOM & _ & ES) | (_ & ->)]; [|exact RD].
  pose proof (ZdRdiPrimeU.prime_frame ds bits value s' rc E) as FR.
  specialize (GP CK). specialize (GS CK).
  destruct RD as (DW & D0 & DG & HW & AD & LF).
  pose proof (r_hz_init ds GS) as Z1.
  assert (HN : ZdRdiDefU.r_hn ds = set_gzhead (set_status ds (ZdRdiDefU.r_hst (ds_status ds))) 0)
    by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg; rewrite Z1; reflexivity).
  assert (HST : ZdRdiDefU.r_hst (ds_status ds) = ds_status ds)
    by (unfold ZdRdiDefU.r_hst; destruct GS as [E1|E1]; rewrite E1; reflexivity).
  rewrite HST in HN.
  (* the bit buffer, the pending window and cells before the call: DI at gzhead 0, r_DIG's DI with a record *)
  assert (PRE : 0 <= ds_bi_valid ds <= 16 /\ 0 <= ds_bi_buf ds < 2 ^ 16 /\ ds_pending_out ds = 0
                /\ DeflateInvKeep.u8a (ds_pending_buf ds)).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
    - exact (pre_of_DI ds (D0 G) GP).
    - destruct (DG G) as ((D & _) & _). rewrite HN in D.
      assert (P0h : ds_pending (set_gzhead (set_status ds (ds_status ds)) 0) = 0) by (destruct ds; exact GP).
      pose proof (pre_of_DI _ D P0h) as Q. destruct ds; exact Q. }
  destruct PRE as (BV & BB & PO & U0).
  destruct (ZdRdiPrimeU.prime_loop_post ds bits value BR BV BB) as (V' & B' & P').
  pose proof (loop_lt8 19 ds bits value ltac:(lia) BV BB) as V8.
  destruct (loop_buf 20 ds bits value ltac:(lia) BV BB U0) as (LEN & U8).
  rewrite <- ES in V', B', P', V8, LEN, U8.
  pose proof (prime_shape ds s' FR) as SH.
  set (b := ds_bi_buf s') in *. set (v := ds_bi_valid s') in *. set (p := ds_pending s') in *.
  set (pb := ds_pending_buf s') in *. clearbody b v p pb.
  assert (ROOM' : 8 * p + v <= 8 * (ds_lit_bufsize ds * 4)).
  { unfold Buf_size in ROOM. change (Z.shiftr (16 + 7) 3) with 2 in ROOM. lia. }
  rewrite SH.
  unfold ZdRdiDefU.dsk_rdi.
  assert (EG : ds_gzhead (set4 ds b v p pb) = ds_gzhead ds) by (destruct ds; reflexivity).
  rewrite EG.
  split; [intros G; exact (dwf_set4 ds b v p pb (DW G) LEN)|].
  split; [intros G; exact (DI_set4 ds b v p pb (D0 G) GS GP ltac:(lia) B' ltac:(lia) ROOM' LEN U8)|].
  split.
  { intros G. destruct (DG G) as ((D & RB) & ST & WR).
    assert (HN' : ZdRdiDefU.r_hn (set4 ds b v p pb) = set4 (ZdRdiDefU.r_hn ds) b v p pb).
    { pose proof (r_hz_init (set4 ds b v p pb) ltac:(destruct ds; exact GS)) as Z2.
      unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg. rewrite Z1, Z2. destruct ds; reflexivity. }
    split; [split|].
    - rewrite HN', HN. rewrite HN in D. apply DI_set4; [exact D | destruct ds; exact GS | destruct ds; exact GP | lia
        | exact B' | lia | destruct ds; exact ROOM' | destruct ds; exact LEN | exact U8].
    - assert (Ebv : ds_bi_valid (set4 ds b v p pb) = v) by reflexivity.
      assert (Ebb : ds_bi_buf (set4 ds b v p pb) = b) by reflexivity.
      assert (Est : ds_status (set4 ds b v p pb) = ds_status ds) by reflexivity.
      rewrite Ebv, Ebb, Est.
      split; [lia|]. split; [exact B'|]. split; [| intros _; lia].
      intros Hh. exfalso. destruct GS as [E1|E1]; rewrite E1 in Hh; cbv in Hh; discriminate Hh.
    - destruct ds. split; [exact ST | exact WR]. }
  destruct ds. split; [exact HW|]. split; [exact AD| exact LF].
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (                 ): RDI_PRIME over Api14.deflatePrime14_m *)
(* ===================================================================== *)

(** under the row's guard nothing is pending, so pending_out = 0 (DI's di_po0) and the 1.4 pending move is the
    identity; lit_bufsize >= 128 (dcfg), so 1.3.1's room test passes there *)
Lemma prime_pre14 : forall ds z, ZdRdiDefU.dsk_rdi ds z -> ds_pending ds = 0 ->
  ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE ->
  ds_pending_out ds = 0 /\ 128 <= ds_lit_bufsize ds.
Proof.
  intros ds z RD GP GS. destruct RD as (DW & D0 & DG & HW & AD & LF).
  pose proof (r_hz_init ds GS) as Z1.
  assert (HN : ZdRdiDefU.r_hn ds = set_gzhead (set_status ds (ZdRdiDefU.r_hst (ds_status ds))) 0)
    by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg; rewrite Z1; reflexivity).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
  - pose proof (pre_of_DI ds (D0 G) GP) as (_ & _ & PO & _).
    pose proof (DeflateInv.dcfg_sizes ds (proj1 (D0 G))) as (_ & _ & (LB & _) & _).
    split; [exact PO | exact LB].
  - destruct (DG G) as ((D & _) & _). rewrite HN in D.
    assert (P0h : ds_pending (set_gzhead (set_status ds (ZdRdiDefU.r_hst (ds_status ds))) 0) = 0)
      by (destruct ds; exact GP).
    pose proof (pre_of_DI _ D P0h) as (_ & _ & PO & _).
    pose proof (DeflateInv.dcfg_sizes _ (proj1 D)) as (_ & _ & (LB & _) & _).
    split; [destruct ds; exact PO | destruct ds; exact LB].
Qed.

Theorem rdi_prime : ZdRdiStmtU.RDI_PRIME.
Proof.
  intros ds z bits value R4 RD G1 G2 GP GS.
  pose proof (rdi_prime131 ds z bits value R4 RD G1 G2 GP GS) as OLD.
  unfold Api14.deflatePrime14_m. unfold deflatePrime_m in OLD.
  assert (CKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false)
    by (destruct (deflateStateCheck ds); [left | right]; reflexivity).
  destruct CKd as [CK | CK]; [rewrite CK; exact RD|].
  assert (BRd : ((bits <? 0) || (16 <? bits))%bool = true \/ ((bits <? 0) || (16 <? bits))%bool = false)
    by (destruct ((bits <? 0) || (16 <? bits))%bool; [left | right]; reflexivity).
  destruct BRd as [BR | BR]; [rewrite CK, BR; exact RD|].
  destruct (prime_pre14 ds z RD (GP CK) (GS CK)) as (PO & LB).
  assert (EP : Api14.pend_to_start ds = ds) by (unfold Api14.pend_to_start; rewrite PO; reflexivity).
  rewrite CK, BR, EP. cbv zeta.
  destruct (ds_pending_buf_size ds - ds_pending ds <? Z.shiftr (ds_bi_valid ds + bits) 3); [exact RD|].
  assert (RT : (ds_lit_bufsize ds <? ds_pending_out ds + Z.shiftr (Buf_size + 7) 3) = false).
  { rewrite PO. apply Z.ltb_ge. unfold Buf_size. change (Z.shiftr (16 + 7) 3) with 2. lia. }
  rewrite CK, BR, RT in OLD. exact OLD.
Qed.
