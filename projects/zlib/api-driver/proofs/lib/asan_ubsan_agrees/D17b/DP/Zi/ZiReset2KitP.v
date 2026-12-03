(*         (Part D, ZI_RESET2_P,           ): the PLAIN-build twins of the U lemmas ZI_RESET2 uses, over DPImg / AddrP /
   ZRepP / ZiRepP / IS6P / ZRepLawsP (                  whole-token renames, nothing else):
   - pc-inflate's reset kit (DU/Zi/ZiResetU*, their envz8 kit section): is6_dmax, rw_cells_split8 / join44, fupdW /
     fields_fupdW / is6_fupdW / fupdW_go, zsrep_upd, srep_inf_at_updW (names + P);
   -        's DU/Zi/ZiSetdictRep: is6_arrays_agree, win_agree, srep_inf_at_agree (names + P);
   - hand-written (the block below): ZiUpdU.cell_rw_C4 / C8 / cell_eqm32, ZiCopyWalkULem.rw_cells_cons2 /
     rpres_of_munch', ZiEndWalkUProof.zs4_cells_split / strm_mode_split (names + P).
   Re-point to the owners' P twins when they exist. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiEndWalkU.   (* zs4_cells: an image-free cell list *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepP ZiRepP.   (* zsrep; srep_inf_at and its parts, unqualified *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** hand-written twins (ZiUpdU, ZiCopyWalkULem, ZiEndWalkUProof) *)
Lemma wr_at_subP : forall (m : mem) A n A' n', wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' -> wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) L1 L2 L3. split; [lia|]. split; [lia|]. intros j Hj.
  replace (A' + j) with (A + (A' - A + j)) by lia. apply H. lia.
Qed.
Lemma cell_rw_C8P : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> wr_at psegs m A n -> A <= a -> a + 8 <= A + n ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subP; [exact W| lia| lia| lia].
Qed.
Lemma cell_rw_C4P : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> wr_at psegs m A n -> A <= a -> a + 4 <= A + n ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subP; [exact W| lia| lia| lia].
Qed.
Lemma cell_eqm32P : forall (m : mem) a v v', MemRel.cell psegs m a 4 v -> v mod 2^32 = v' mod 2^32 -> MemRel.cell psegs m a 4 v'.
Proof.
  intros m a v v' C E. unfold MemRel.cell in *. rewrite C. f_equal.
  rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). rewrite <- (Z_to_le_bytes_mod 4 v' 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.
Lemma rw_cells_cons2P : forall m A c1 c2 cs,
  rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
Proof.
  intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite rw_cells_app. cbn [cells_size].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma rpres_of_munch'P : forall LB SP (X : Z -> Prop) W (m m' : mem),
  munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ X a -> outside W a) -> rpres LB SP X m m'.
Proof.
  intros LB SP X W m m' MU WM H a Ha HC HX. split.
  - apply MU. rewrite wa_unsigned by lia. apply H; assumption.
  - intros W0. apply WM. exact W0.
Qed.
Lemma zs4_cells_splitP : forall m pv state za zf opq,
  rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells state za zf opq) <->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 state)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)].
Proof.
  intros. unfold ZiEndWalkU.zs4_cells. rewrite !rw_cells_cons2P. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia. reflexivity.
Qed.
Lemma strm_mode_splitP : forall m S strm mode,
  rw_cells psegs m S [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode)] <->
  rw_cells psegs m S [C8 (Z_to_bv 64 strm)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 mode)].
Proof. intros. rewrite rw_cells_cons2P. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. Qed.

(** ** ported chunks *)

(** IS6 has no read lemma for dmax (+28): the scalar list's seventh field *)
Lemma is6_dmaxP : forall mem S p s, IS6P.is6_scalars mem S p s -> MemRel.cell psegs mem (S + 32) 4 (is_dmax s).
Proof.
  intros mem S p s H. unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** ** two adjacent 4-byte fields as one 8-byte cell (the code stores mode / last, flags / dmax, sane / back with one sd) *)
Lemma le_bytes_addP : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_splitP : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_addP. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rw_cells_split8P : forall (m : mem) A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 (v / 2^32))].
Proof.
  intros m A v H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. symmetry. apply le8_splitP.
Qed.

Lemma rw_cells_join44P : forall (m : mem) A a b, rw_cells psegs m A [C4 (Z_to_bv 64 a); C4 (Z_to_bv 64 b)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (a mod 2^32 + 2^32 * (b mod 2^32)))].
Proof.
  intros m A a b H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv, le8_splitP.
  pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)). pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
  f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 (a mod 2^32 + 2^32 * (b mod 2^32)) 32) by (cbn; lia).
    rewrite <- (Z_to_le_bytes_mod 4 a 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

(** ** the scalar list after writes to a list of ranges Wr (ZiUpdU.fupd with a write list; plain twin) *)
Fixpoint fupdWP (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdWP Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdWP : forall (m m' : mem) Wr A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWP Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' Wr A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZRepLawsP.cell_agree m m' _ w _ C); [intros x Hx; apply AG; [lia| eapply disjoint_outside; [exact D| exact Hx]]| lia | lia].
Qed.

Lemma is6_fupdWP : forall (m m' : mem) Wr S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWP Wr m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' Wr S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdWP m m' Wr S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed fupdWP: unchanged fields by disjointness, written ones by the given cells *)
Ltac fupdWP_go Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** ** the z_stream after writes to its counters (total_in / total_out / msg / data_type / adler), the rest untouched.
    zlib 1.4: the reset also stores data_type (pv + 88), so its cell is a premise at m' like the other four. *)
Lemma zsrep_updP : forall (m m' : mem) pv S z z'' Wr,
  zsrep m pv S z ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 88 \/ pv + 104 <= x < pv + 112 -> outside Wr x) ->
  rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z''))] ->
  (exists ma, ZRepP.zmsgP (zs_msg z'') = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]) ->
  rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 (zs_data_type z''))] ->
  rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (zs_adler z''))] ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  -2^31 <= zs_data_type z'' < 2^31 ->
  zsrep m' pv S z''.
Proof.
  intros m m' pv S z z'' Wr ZS AG OUT TI TO MS DTC AD R1 R2 R3 R4.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  assert (AGR : forall A n cs, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = n -> 0 <= A -> A + n <= 2^64 ->
                  (forall x, A <= x < A + n -> outside Wr x) -> rw_cells psegs m' A cs).
  { intros A n cs H En A0 A1 HO. eapply ZRepLawsP.rw_cells_agree; [exact H|]. intros x Hx. apply AG; [lia| apply HO; lia]. }
  unfold zsrep, zsrep_hz.
  split; [eapply AGR; [exact CST| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZA| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZF| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact COP| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [exact TI|]. split; [exact TO|].
  split; [exact DTC|].
  split; [exact AD|]. split; [exact MS|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply AGR; [exact CNI| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAI| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CNO| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAO| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    eapply AGR; [exact CRS| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]. }
  repeat split; lia.
Qed.

(** ** srep_inf_at after writes to a list of ranges (the struct's scalars and the z_stream's), with a new z_stream
    and a new header witness given by the caller (ZiUpdU.srep_inf_at_upd for several writes) *)
Lemma srep_inf_at_updWP : forall (m m' : mem) L HA pv z z' s s2 S W h h' Wr,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  (forall x, S + 168 <= x < S + 7160 -> outside Wr x) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> outside Wr x) ->
  zsrep m' pv S z' -> gzh_addr HA (is_head s2) h' ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z' s2 S W h'.
Proof.
  intros m m' L HA pv z z' s s2 S W h h' Wr SAt AG WM OA OW ZS' GZ SC2 ELN EWK ECD EWN ESB EWB RG2 IV2.
  destruct SAt as (ZS & _ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; [lia| apply OA; lia]).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZS'.
  - exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; [lia| apply (OW WNZ); lia] | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks, isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

(** the arrays (lens / work / codes, S + 168 .. S + 7160) under agreement *)
Lemma is6_arrays_agreeP : forall (m m' : mem) S s,
  IS6P.is6_arrays m S s -> (forall x, S + 168 <= x < S + 7160 -> m' (wa x) = m (wa x)) -> 0 <= S -> S + 7176 <= 2^64 ->
  IS6P.is6_arrays m' S s.
Proof.
  intros m m' S s ARR AG S0 SH.
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in *.
  destruct ARR as (LN & WK & CD).
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; lia).
  split; [|split].
  - eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
Qed.

(** the window's cells under agreement *)
Lemma win_agreeP : forall (m m' : mem) W n f,
  MemRel.cells psegs m W 1 1 n f -> (forall x, W <= x < W + n -> m' (wa x) = m (wa x)) -> 0 <= W -> W + n <= 2^64 ->
  MemRel.cells psegs m' W 1 1 n f.
Proof.
  intros m m' W n f C AG W0 WH. 
  eapply ZRepLawsP.cells_agree_in with (lo := W) (len := n); [exact C | exact AG | lia | lia | lia | lia |].
  destruct (Z_le_gt_dec n 0); [left; lia| right; cbn; lia].
Qed.

Lemma srep_inf_at_agreeP : forall (m m' : mem) L HA pv z s S W h,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) ->
  (forall x, S <= x < S + IS_SIZE -> m' (wa x) = m (wa x)) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> m' (wa x) = m (wa x)) ->
  srep_inf_at m' L HA pv z s S W h.
Proof.
  intros m m' L HA pv z s S W h SAt AP AS AW.
  destruct SAt as (ZS & GZ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS_SIZE, ISLayout.isl_SIZE in *.
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact (ZRepLawsP.zsrep_agree m m' pv S z ZS AP).
  - exact GZ.
  - unfold IS6P.is6_scalars in *.
    eapply ZRepLawsP.fields_agree_in; [exact SC| exact IS6P.is6_layout_within| | |];
      [intros x Hx; apply AS; unfold IS6P.is6_SIZE in Hx; cbn in Hx; lia| lia| unfold IS6P.is6_SIZE; cbn; lia].
  - eapply is6_arrays_agreeP; [exact ARR| intros x Hx; apply AS; lia| lia| lia].
  - intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply win_agreeP; [exact (WN WNZ)| exact (AW WNZ)| lia| lia].
  - exact RG.
  - exact BLK.
  - unfold isk_wr. split; [| split].
    + eapply ZRepLawsP.wr_at_agree; [exact WS| intros x Hx; apply AS; unfold IS_SIZE, ISLayout.isl_SIZE in *; lia].
    + intros WNZ. eapply ZRepLawsP.wr_at_agree; [exact (WW WNZ)| exact (AW WNZ)].
    + eapply ZRepLawsP.wr_at_agree; [exact WZ| exact AP].   (* isk_wr r7: the z_stream *)
  - exact APt.
  - exact IV.
Qed.

