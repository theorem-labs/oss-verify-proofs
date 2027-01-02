(*         (Part D,           ): ZI_P's resetkeep field (ZiStmtDP.inflateResetKeep_stmtP) on the concrete srep_inf (ZiRepP),
   on the set-16 PLAIN build, the twin of pc-inflate's                (the reset field is in ZiResetRP.v, as U splits
   them). inflateResetKeep stores the reset values into the state's scalars and the z_stream's counters. Made by
                              ; the plain walk differs from U's in UBSan's two alignment checks and in the order of the
   reset stores (the plain build schedules the z_stream's counter stores earlier). Every name here carries a Pr suffix. NEW.
                    , zlib 1.4: the lemmas and the post are DU/Zi/ZiResetU's 1.4 text under the name map the two
   1.3.1 twins show (                ): the 1.4 offsets, data_type := 0 (the z_stream's cell at pv + 88 is written),
   the        (b) twin relation (SEQr), is6_set_rq for the reset2 / hooked-reset proofs. The walk is the plain 1.4
   code's (               P inflateResetKeep, deflate_slow+0x4a8, 196 bytes): the same step count as U's without the two
   alignment checks; the z_stream's three counter stores now come before the wrap load. *)
(*                      (      G10, r2):     re-points, and the FORCED drop of resetkeep_P: r2 does not link
   inflateResetKeep (note in Section ResetP). The shared reset lemmas stay for inflateReset / inflateReset2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.   (*      ZiStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiEndWalkP ZiEndWalkPProof ZiLawsP ZiUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem ZiApiP ZiApiKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepP ZiRepP.   (* zsrep; srep_inf_at and its parts (the lemmas below state them unqualified) *)
Ltac hide_hPr H := let T := type of H in change (hide T) in H.   (* lia splits on every visible disjunction *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** IS6 has no read lemma for dmax (+28): the scalar list's seventh field *)
Lemma is6_dmaxPr : forall mem S p s, IS6P.is6_scalars mem S p s -> MemRel.cell DPImg.psegs mem (S + 32) 4 (is_dmax s).
Proof.
  intros mem S p s H. unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** lwu on a sign-extended int *)
Lemma zx32_valPr : forall w, bv_unsigned (zx32 (Z_to_bv 64 w)) = w mod 2^32.
Proof.
  intros w. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite (Z.mod_small ((w mod 2^64) mod 2^32) (2^64)) by (pose proof (Z.mod_pos_bound (w mod 2^64) (2^32)); lia).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.

Lemma bv64_mod32Pr : forall w, bv_unsigned (Z_to_bv 64 w) mod 2^32 = w mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.

Lemma land1_mod32Pr : forall w, Z.land (w mod 2^32) 1 = Z.land w 1.
Proof.
  intros w. change 1 with (Z.ones 1). rewrite !Z.land_ones by lia.
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^31); reflexivity].
Qed.

(** ** two adjacent 4-byte fields as one 8-byte cell (the code stores mode / last, flags / dmax, sane / back with one sd) *)
Lemma le_bytes_addPr : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_splitPr : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_addPr. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rw_cells_split8Pr : forall (m : mem) A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 (v / 2^32))].
Proof.
  intros m A v H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. symmetry. apply le8_splitPr.
Qed.

Lemma rw_cells_join44Pr : forall (m : mem) A a b, rw_cells psegs m A [C4 (Z_to_bv 64 a); C4 (Z_to_bv 64 b)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (a mod 2^32 + 2^32 * (b mod 2^32)))].
Proof.
  intros m A a b H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv, le8_splitPr.
  pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)). pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
  f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 (a mod 2^32 + 2^32 * (b mod 2^32)) 32) by (cbn; lia).
    rewrite <- (Z_to_le_bytes_mod 4 a 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

(** ** the scalar list after writes to a list of ranges Wr (ZiUpdP.fupdPu with a write list) *)
Fixpoint fupdWPr (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdWPr Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdWPr : forall (m m' : mem) Wr A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWPr Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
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

Lemma is6_fupdWPr : forall (m m' : mem) Wr S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWPr Wr m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' Wr S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars, DPImg.psegs in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdWPr m m' Wr S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed fupdWPr: unchanged fields by disjointness, written ones by the given cells *)
Ltac fupdW_goPr Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** ** inflateResetKeep's model, on the state and on the z_stream (InflateApi2 at the reference variant) *)
Definition rk_updPr (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax (iset_flags
    (iset_havedict (iset_last (iset_mode (iset_total s 0) HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

(* zlib 1.4 (inflate.c l.107): strm->data_type = 0, after msg and before adler (Inflate.inflateResetKeep) *)
Definition zrkPr (s : inflate_state) (z : zstrm) : zstrm :=
  let z1 := zs_set_data_type 0 (zs_set_msg MSG_NULL (zs_set_total_in 0 (zs_set_total_out 0 z))) in
  if negb (is_wrap s =? 0) then zs_set_adler (Z.land (is_wrap s) 1) z1 else z1.

Lemma rk_modelPr : forall s z, Inflate.inflateStateCheck s = false -> InflateApi2.inflateResetKeep_m s z = (rk_updPr s, zrkPr s z, Z_OK).
Proof. intros s z CK. unfold InflateApi2.inflateResetKeep_m, Inflate.inflateResetKeep. rewrite CK. reflexivity. Qed.

(** the projections through rk_updPr *)
Ltac rkpPr := unfold rk_updPr; cbn [iset_back iset_sane iset_next iset_distcode iset_lencode iset_bits iset_hold iset_head iset_dmax
  iset_flags iset_havedict iset_last iset_mode iset_total
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** SEQ across the reset: every live predicate is off at HEAD, the rest is the core tuple and WDW *)
Lemma seq_rkPr : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rk_updPr s1) (rk_updPr s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; rkpPr; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; intros [H|H]; discriminate H|].   (* F1: the length premise is a disjunction *)
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [rkpPr; unfold LENLENS, HEAD; intros H; lia|].
  split; [rkpPr; unfold CODELENS, HEAD; intros H; lia|].
  split; [rkpPr; intros _ i Hi; lia|].
  split; [exact WD|].
  (* SEQ respec: the have-in-SYNC conjunct is off at HEAD *)
  split; [| intros H; exfalso; revert H; rkpPr; vm_compute; discriminate].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & _ & W3). split; [exact W1|]. split; [reflexivity| exact W3].
Qed.

(** walk a conjunction hypothesis and the goal's in step (ZiUpdP.conj_mapPu, with a computed fallback) *)
Ltac conj_map2Pr H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2];
      split; [first [exact H1 | lia | (vm_compute; reflexivity) | (vm_compute; split; discriminate)] | conj_map2Pr H2]
  | _ => first [exact H | lia | (vm_compute; reflexivity)]
  end.

Lemma isk_ranges_rkPr : forall s, isk_ranges s -> isk_ranges (rk_updPr s).
Proof. intros s RG. unfold isk_ranges in *. rkpPr. unfold HEAD, SYNC. conj_map2Pr RG. Qed.

Lemma isk_inv_rkPr : forall s S W, isk_inv s S W -> isk_inv (rk_updPr s) S W.
Proof. intros s S W IV. exact IV. Qed.

(** ** the z_stream after writes to its counters (total_in / total_out / msg / data_type / adler), the rest untouched.
    zlib 1.4: the reset also stores data_type (pv + 88), so its cell is a premise at m' like the other four. *)
Lemma zsrep_updPr : forall (m m' : mem) pv S z z'' Wr,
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
    and a new header witness given by the caller (ZiUpdP.srep_inf_at_updPu for several writes) *)
Lemma srep_inf_at_updWPr : forall (m m' : mem) L HA pv z z' s s2 S W h h' Wr,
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
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA, DPImg.psegs in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; [lia| apply OA; lia]).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZS'.
  - exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA, DPImg.psegs.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - unfold DPImg.psegs. rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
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

(** ** the scalars after inflateResetKeep's writes (Wr = its seven ranges in the struct), from the cells at m'.
    zlib 1.4 offsets: mode 8, last 12, havedict 24, flags 28, dmax 32, total 48, head 56, hold 96, bits 104,
    lencode 120, distcode 128, next 160, sane 7160, back 7164. wrap (16), reqwrap (20), reqbits (64), wbits (68) are
    outside Wr: inflateResetKeep does not write them. *)
Lemma is6_set_rkPr : forall (m m' : mem) S p s h Wr,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 16); (S + 24, S + 36); (S + 48, S + 64); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
        (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 -> MemRel.cell psegs m' (S + 96) 8 0 ->
  MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p (iset_head (rk_updPr s) 0).
Proof.
  intros m m' S p s h Wr SC S0 S1 AG EW C8 C12 C24 C28 C32 C48 C56 C96 C104 C120 C128 C160 C7160 C7164. subst Wr.
  eapply is6_fupdWPr; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWPr].
  fupdW_goPr ltac:(first [exact C8| exact C12| exact C24| exact C28| exact C32| exact C48| exact C56| exact C96
                        | exact C104| exact C120| exact C128| exact C160| exact C7160| exact C7164]).
Qed.

(** ** inflateReset = the window counters to 0, then inflateResetKeep (Inflate.inflateReset) *)
Definition rw_updPr (s : inflate_state) : inflate_state := iset_wnext (iset_whave (iset_wsize s 0) 0) 0.

Lemma r_modelPr : forall s z, Inflate.inflateStateCheck s = false -> InflateApi2.inflateReset_m s z = (rk_updPr (rw_updPr s), zrkPr s z, Z_OK).
Proof.
  intros s z CK. assert (CK' : Inflate.inflateStateCheck (rw_updPr s) = false) by exact CK.
  rewrite <- (rk_modelPr (rw_updPr s) z CK'). unfold InflateApi2.inflateReset_m, InflateApi2.inflateResetKeep_m, Inflate.inflateReset.
  rewrite CK. reflexivity.
Qed.

Lemma seq_rwPr : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rw_updPr s1) (rw_updPr s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; unfold rw_updPr; cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits]; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact WA|]. split; [exact LE|]. split; [exact LB|]. split; [exact LD|].
  split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [exact LN|]. split; [exact CL|]. split; [exact CD|].
  split; [intros i Hi; exfalso; change (is_whave (rw_updPr s1)) with 0 in Hi; lia|].
  (* SEQ respec: mode and have are kept *)
  split; [| unfold rw_updPr; cbn [iset_wnext iset_whave iset_wsize is_mode is_have]; exact HVo].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & W2 & _ & _ & _ & W6).
  unfold rw_updPr. cbn [iset_wnext iset_whave iset_wsize is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window].
  split; [exact W1|]. split; [exact W2|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  destruct (is_window_blk s1); [destruct W6 as (W6 & _); split; [exact W6| left; reflexivity]
                                | destruct W6 as (_ & W6); split; [reflexivity| exact W6]].
Qed.

Lemma isk_ranges_rwPr : forall s, isk_ranges s -> isk_ranges (rw_updPr s).
Proof.
  intros s RG. unfold isk_ranges in *. unfold rw_updPr. cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
    is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits]. conj_map2Pr RG.
Qed.

Lemma isk_inv_rwPr : forall s S W, isk_inv s S W -> isk_inv (rw_updPr s) S W.
Proof.
  intros s S W (I1 & I2 & I3 & I4 & I5 & _). unfold isk_inv.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

(** the scalars after the pure inflateReset's writes: inflateResetKeep's seven ranges and the window counters
    (wsize 72, whave 76, wnext 80) *)
Lemma is6_set_rPr : forall (m m' : mem) S p s h Wr,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 16); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
        (S + 160, S + 168); (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p (iset_head (rk_updPr (rw_updPr s)) 0).
Proof.
  intros m m' S p s h Wr SC S0 S1 AG EW C8 C12 C24 C28 C32 C48 C56 C72 C76 C80 C96 C104 C120 C128 C160 C7160 C7164. subst Wr.
  eapply is6_fupdWPr; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWPr].
  fupdW_goPr ltac:(first [exact C8| exact C12| exact C24| exact C28| exact C32| exact C48| exact C56| exact C72
                        | exact C76| exact C80| exact C96| exact C104| exact C120| exact C128| exact C160| exact C7160| exact C7164]).
Qed.

(** zlib 1.4's inflateReset2 / hooked inflateReset: wrap (16), reqwrap (20), reqbits (64) and wbits (68) are stored
    too (reset2: the computed pair into both; the hooked reset: wrap := reqwrap, wbits := reqbits), then the pure
    reset. Wr covers [S + 8, S + 36) and [S + 48, S + 84) whole, so every scalar in them is a cell premise. *)
Lemma is6_set_rq : forall (m m' : mem) S p s h Wr wr rqw wb rqb,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 36); (S + 48, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 16) 4 wr -> MemRel.cell psegs m' (S + 20) 4 rqw ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 64) 4 rqb -> MemRel.cell psegs m' (S + 68) 4 wb ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p
    (iset_head (rk_updPr (rw_updPr (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) rqw) wb) rqb))) 0).
Proof.
  intros m m' S p s h Wr wr rqw wb rqb SC S0 S1 AG EW C8 C12 C16 C20 C24 C28 C32 C48 C56 C64 C68 C72 C76 C80 C96 C104
         C120 C128 C160 C7160 C7164. subst Wr.
  eapply is6_fupdWPr; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWPr].
  fupdW_goPr ltac:(first [exact C8| exact C12| exact C16| exact C20| exact C24| exact C28| exact C32| exact C48| exact C56
                        | exact C64| exact C68| exact C72| exact C76| exact C80| exact C96| exact C104| exact C120
                        | exact C128| exact C160| exact C7160| exact C7164]).
Qed.

Section ResetP.
  Context {rc : runConstT}.

  (*                      (      G10, FORCED,             /    ): r2 does not link inflateResetKeep, and       's Tr2/Sp
     ZiStmtDP (the one r2 copy,    ) has no inflateResetKeep_stmtP. So r2a's theorem resetkeep_P (l.427-646) is dropped.
     No other text uses it. The lemmas above (rk_updPr, is6_set_rkPr, r_modelPr ...) are unchanged: inflateReset and
     inflateReset2 still reach the model's inflateResetKeep inside zlib. *)


End ResetP.
