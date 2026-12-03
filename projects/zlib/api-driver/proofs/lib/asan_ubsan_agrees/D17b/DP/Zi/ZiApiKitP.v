(* mmap-port            (the team     's        move: the P contract twins ZI_GH_P, ZI_SYNC_P, ZI_INIT__P over the laid
   srep_infP / ZtHrepP, on env12): the plain-build helpers those contracts share.
   - srep_inf_openP: pc-inflate's ZiApiU.srep_inf_open on the plain image (ZiRepP, IS6P, ZiEndWalkP.zs4_cells);
   -        's DP/Zi/ZiReset2KitP (staged for set-16, not on env12), by text with its P names: fupdWP, fields_fupdWP,
     is6_fupdWP, fupdWP_go, zsrep_updP, srep_inf_at_updWP. Re-point there once that file lays;
   - the twins of ZiUpdU's isp / conj_map / struct_blk / window_blk, and seq_upd_headP, munch_agP;
   - c4_split1P: an lbu of an int cell (P_reset_head.c8_split1P's shape);
   - the gz_header record after inflateGetHeader's store head->done = 0: gzh_cells_done0P, obuf_cells0_agreeP,
     hfp_structP / hfp_tailP, head_tail_apartP, hrep_done0P.
   The laid P files are cited by name: ZiKillP (seq_core3, cell_rw_C4 / C8), ZiEndWalkPProof (zs4_cells_split,
   strm_mode_split), ZiLawsP (in_inf_self / in_inf_win). Addresses through AddrP only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.   (* zlib 1.4: the twin's requested pair *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepP ZiRepP.   (* zsrep, grant_at; srep_inf_at and its parts, unqualified *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** ** the shared opening: the twin, its exact part, and the cells every API prologue reads (ZiApiU.srep_inf_open).
    zlib 1.4 (       (b), as ZiApiU): the twin's relation is ZiSeqR.SEQr (SEQ and the same requested pair);
    [srep_inf_openP_r] gives both parts, for the calls that build a new representation; [srep_inf_openP] the SEQ
    alone, as before. *)
Lemma srep_inf_openP_r : forall (m : mem) L HA pv z ist, ZiRepP.srep_inf m L HA pv z ist ->
  exists st' S W h, (InflateIeq.SEQ ist st' /\ ZiSeqR.rqp st' = ZiSeqR.rqp ist) /\ srep_inf_at m L HA pv z st' S W h
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0)
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode ist))]
  /\ wr_at psegs m S 7176
  /\ S mod 8 = 0 /\ (0 < S /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)) /\ S + 7176 <= 2^47
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64 /\ HEAD <= is_mode ist <= SYNC.
Proof.
  intros m L HA pv z ist (st' & (SQ & RQ) & S & W & h & SAt). exists st', S, W, h.
  split; [exact (conj SQ RQ)|]. split; [exact SAt|].
  destruct (ZiKillP.seq_core3 ist st' SQ) as (EMD & _ & _).
  destruct SAt as (ZSr & _ & SC & _ & _ & RG & _ & WRb & _ & IV).
  destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof (IS6P.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6P.is6_mode _ _ _ _ SC) as CMODE.
  cbn [ISLayout.q_strm is_mode iset_head] in CSTRM, CMODE. rewrite EMD in CMODE.
  destruct WRb as (WRS & _). unfold IS_SIZE, ISLayout.isl_SIZE in WRS.
  destruct IV as (S8 & SLO & SHI & _). unfold IS_SIZE, ISLayout.isl_SIZE in SLO, SHI.
  destruct RG as (MR & _). rewrite EMD in MR.
  split; [apply ZiEndWalkPProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
  split; [apply ZiEndWalkPProof.strm_mode_split; split;
          [eapply ZiKillP.cell_rw_C8; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia]
          | eapply ZiKillP.cell_rw_C4; [exact CMODE| exact WRS| lia| lia]]|].
  split; [exact WRS|]. split; [exact S8|]. split; [exact SLO|]. split; [exact SHI|]. split; [exact PV0|]. split; [exact PV8|].
  split; [exact PVH| exact MR].
Qed.

Lemma srep_inf_openP : forall (m : mem) L HA pv z ist, ZiRepP.srep_inf m L HA pv z ist ->
  exists st' S W h, InflateIeq.SEQ ist st' /\ srep_inf_at m L HA pv z st' S W h
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0)
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode ist))]
  /\ wr_at psegs m S 7176
  /\ S mod 8 = 0 /\ (0 < S /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)) /\ S + 7176 <= 2^47
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64 /\ HEAD <= is_mode ist <= SYNC.
Proof.
  intros m L HA pv z ist SR. destruct (srep_inf_openP_r _ _ _ _ _ _ SR) as (st' & S & W & h & (SQ & _) & REST).
  exists st', S, W, h. split; [exact SQ| exact REST].
Qed.

(** ** an lbu of an int cell: its low byte, then the other three *)
Lemma c4_split1P : forall segs m A (w : word),
  rw_cells segs m A [C4 w] -> rw_cells segs m A [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned w) 8))].
Proof.
  intros segs m A w [[W B] R].
  assert (E : cells_bytes [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned w) 8))] = cells_bytes [C4 w]).
  { cbn [cells_bytes cbytes app]. unfold le4. cbn [Z_to_le_bytes]. rewrite app_nil_r. reflexivity. }
  assert (W' : cells_wf [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned w) 8))]).
  { cbn. repeat split; try reflexivity; try apply length_Z_to_le_bytes. }
  split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length _ W'), E, (cells_bytes_length _ W). exact R.
Qed.

(** ** the record's projections through its setters (ZiUpdU.isp) *)
Ltac ispP := cbn [iset_sane iset_wrap iset_hold iset_bits iset_head
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** walk a conjunction hypothesis and the goal's conjunction in step: each piece is the old one, or by lia
    (ZiUpdU.conj_map) *)
Ltac conj_mapP H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2]; split; [first [exact H1 | lia] | conj_mapP H2]
  | _ => first [exact H | lia]
  end.

(** ** SEQ across a head update on both sides (the head id is in SEQ's core tuple; nothing else reads it) *)
Lemma seq_upd_headP : forall s1 s2 v, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (iset_head s1 v) (iset_head s2 v).
Proof.
  intros s1 s2 v (E & R). split; [|exact R].
  unfold InflateIeq.icoreq in *. ispP. injection E. intros. congruence.
Qed.

(** ** the munch the stepper leaves, as pointwise agreement *)
Lemma munch_agP : forall W (m m' : mem), munch W m m' -> forall x, 0 <= x < 2^64 -> outside W x -> m' (wa x) = m (wa x).
Proof. intros W m m' MU x Hx Ho. apply MU. rewrite wa_unsigned by lia. exact Ho. Qed.

(** ** the struct's block and the window's block are LB's (ZiUpdU.struct_blk / window_blk) *)
Lemma struct_blkP : forall (L : N -> option block) (LB : list block) s S,
  grant_at L (is_self_blk s) S IS_SIZE ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= S /\ S + IS_SIZE <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s S (blk & EL & ES & EH) IBL. exists blk.
  split; [apply (IBL (is_self_blk s)); [apply ZiLawsP.in_inf_self| exact EL]|].
  unfold HOOK_HDR in ES. lia.
Qed.

Lemma window_blkP : forall (L : N -> option block) (LB : list block) s W n,
  ogrant_at L (is_window_blk s) W n -> W <> 0 ->
  (forall b blk, In b (LibInvD.inf_blks s) -> L b = Some blk -> In blk LB) ->
  exists blk, In blk LB /\ blk_addr blk <= W /\ W + n <= blk_addr blk + blk_size blk.
Proof.
  intros L LB s W n G WNZ IBL. unfold ogrant_at, ogrant_at_hz in G. destruct (is_window_blk s) as [b|] eqn:EB; [|exfalso; exact (WNZ G)].
  destruct G as (blk & EL & ES & EH). exists blk.
  split; [apply (IBL b); [exact (ZiLawsP.in_inf_win s b EB)| exact EL]|].
  unfold HOOK_HDR in ES. lia.
Qed.

(** **        's ZiReset2KitP, by text: the scalar list after writes to a list of ranges Wr *)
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

(** the z_stream after writes to its counters (total_in / total_out / msg / adler), the rest untouched *)
Lemma zsrep_updP : forall (m m' : mem) pv S z z'' Wr,
  zsrep m pv S z ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 96 \/ pv + 104 <= x < pv + 112 -> outside Wr x) ->
  rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z''))] ->
  (exists ma, ZRepP.zmsgP (zs_msg z'') = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]) ->
  rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (zs_adler z''))] ->
  zs_data_type z'' = zs_data_type z ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  zsrep m' pv S z''.
Proof.
  intros m m' pv S z z'' Wr ZS AG OUT TI TO MS AD DT R1 R2 R3.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & CDT & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & RDT & PV0 & PV8 & PVH).
  assert (AGR : forall A n cs, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = n -> 0 <= A -> A + n <= 2^64 ->
                  (forall x, A <= x < A + n -> outside Wr x) -> rw_cells psegs m' A cs).
  { intros A n cs H En A0 A1 HO. eapply ZRepLawsP.rw_cells_agree; [exact H|]. intros x Hx. apply AG; [lia| apply HO; lia]. }
  unfold zsrep, zsrep_hz. rewrite DT.
  split; [eapply AGR; [exact CST| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZA| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZF| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact COP| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [exact TI|]. split; [exact TO|].
  split; [eapply AGR; [exact CDT| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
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

(** srep_inf_at after writes to a list of ranges (the struct's scalars and the z_stream's), with a new z_stream and a
    new header witness given by the caller (ZiUpdU.srep_inf_at_upd for several writes) *)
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

(** ** the gz_header record after inflateGetHeader's store head->done = 0 (4 bytes at +72 of the 80-byte struct) *)
Lemma gzh_cells_done0P : forall (m m' : mem) HA id s g, ZtRepP.gzh_cells m HA id s g ->
  (forall x, s <= x < s + 72 \/ s + 76 <= x < s + 80 -> m' (wa x) = m (wa x)) ->
  rw_cells psegs m' (s + 72) [C4 (Z_to_bv 64 0)] ->
  ZtRepP.gzh_cells m' HA id s (gzh_set_done g 0).
Proof.
  intros m m' HA id s g (S0 & S8 & SH & ex & nm & cm & P1 & P2 & P3 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10
                          & C11 & C12 & C13 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10) AG CD.
  assert (AGR : forall A cs, rw_cells psegs m A cs -> s <= A ->
                  (A + Z.of_nat (cells_size cs) <= s + 72 \/ s + 76 <= A /\ A + Z.of_nat (cells_size cs) <= s + 80) ->
                  rw_cells psegs m' A cs).
  { intros A cs H L1 L2. eapply ZRepLawsP.rw_cells_agree; [exact H|]. intros x Hx. apply AG. lia. }
  unfold ZtRepP.gzh_cells. unfold gzh_set_done.
  cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
       gzh_comm_max gzh_hcrc gzh_done].
  split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. exists ex, nm, cm.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [apply AGR; [exact C1| lia| cbn; lia]|].
  split; [apply AGR; [exact C2| lia| cbn; lia]|].
  split; [apply AGR; [exact C3| lia| cbn; lia]|].
  split; [apply AGR; [exact C4| lia| cbn; lia]|].
  split; [apply AGR; [exact C5| lia| cbn; lia]|].
  split; [apply AGR; [exact C6| lia| cbn; lia]|].
  split; [apply AGR; [exact C7| lia| cbn; lia]|].
  split; [apply AGR; [exact C8| lia| cbn; lia]|].
  split; [apply AGR; [exact C9| lia| cbn; lia]|].
  split; [apply AGR; [exact C10| lia| cbn; lia]|].
  split; [apply AGR; [exact C11| lia| cbn; lia]|].
  split; [apply AGR; [exact C12| lia| cbn; lia]|].
  split; [exact CD|].
  repeat split; lia.
Qed.

(** a buffer's bytes under agreement on its range *)
Lemma obuf_cells0_agreeP : forall (m m' : mem) HA key o, ZtHrepP.obuf_cells0 m HA key o ->
  (forall p l, HA key = Some p -> o = Some l -> forall x, p <= x < p + Z.of_nat (length l) -> m' (wa x) = m (wa x)) ->
  ZtHrepP.obuf_cells0 m' HA key o.
Proof.
  intros m m' HA key [l|] H AG; [|exact I].
  destruct H as (p & Ep & C & R). exists p. split; [exact Ep|]. split; [|exact R].
  eapply ZRepLawsP.rw_cells_agree; [exact C|]. intros x Hx. apply (AG p l Ep eq_refl).
  unfold ZtRepP.zbytes in Hx. cbn [cells_size csize] in Hx. lia.
Qed.

(** the head range and the buffers' ranges of one header (ZtRepP.head_ranges at a filed id) *)
Definition hd_tail (HA : Z -> option Z) (id : Z) (g : gz_header) : list (Z * Z) :=
  ZtRepP.obuf_range HA (ZtRepP.hkey id 1) (gzh_extra g) ++ ZtRepP.obuf_range HA (ZtRepP.hkey id 2) (gzh_name g)
  ++ ZtRepP.obuf_range HA (ZtRepP.hkey id 3) (gzh_comment g).

Lemma head_ranges_at : forall HA id g hp, HA id = Some hp ->
  ZtRepP.head_ranges HA (id, g) = (hp, 80) :: hd_tail HA id g.
Proof. intros HA id g hp EH. unfold ZtRepP.head_ranges. cbv beta iota. rewrite EH. reflexivity. Qed.

Lemma hfp_structP : forall HA id g hp a, HA id = Some hp -> hp <= a < hp + 80 -> ZtHrepP.hfp HA id g a.
Proof.
  intros HA id g hp a EH Ha. exists (hp, 80). rewrite (head_ranges_at HA id g hp EH). split; [left; reflexivity|].
  cbn [fst snd]. exact Ha.
Qed.

Lemma hfp_tailP : forall HA id g r a, In r (hd_tail HA id g) -> fst r <= a < fst r + snd r -> ZtHrepP.hfp HA id g a.
Proof.
  intros HA id g r a Hr Ha. exists r. split; [|exact Ha].
  unfold ZtRepP.head_ranges. cbv beta iota. apply in_or_app. right. exact Hr.
Qed.

(** the first range of an apart list lies apart from every later one *)
Lemma ranges_apart_hd : forall a rs b, ZtRepP.ranges_apart (a :: rs) -> In b rs ->
  fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Proof.
  intros a rs b RA Hb. apply In_nth_error in Hb. destruct Hb as (j & Hj).
  exact (RA 0%nat (S j) a b ltac:(lia) eq_refl Hj).
Qed.

Lemma head_tail_apartP : forall HA id g hp r, HA id = Some hp -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (id, g)) ->
  In r (hd_tail HA id g) -> hp + 80 <= fst r \/ fst r + snd r <= hp.
Proof.
  intros HA id g hp r EH RA Hr. rewrite (head_ranges_at HA id g hp EH) in RA.
  pose proof (ranges_apart_hd _ _ _ RA Hr) as D. cbn [fst snd] in D. lia.
Qed.

(** a filed buffer's range is in the header's tail *)
Lemma obuf_in_tail : forall HA id g k o p l, HA (ZtRepP.hkey id k) = Some p -> o = Some l ->
  (k = 1 /\ o = gzh_extra g \/ k = 2 /\ o = gzh_name g \/ k = 3 /\ o = gzh_comment g) ->
  In (p, Z.of_nat (length l)) (hd_tail HA id g).
Proof.
  intros HA id g k o p l Ep Eo K. unfold hd_tail, ZtRepP.obuf_range.
  destruct K as [(-> & Ek)|[(-> & Ek)|(-> & Ek)]]; rewrite <- Ek, Eo, Ep.
  - apply in_or_app. left. left. reflexivity.
  - apply in_or_app. right. apply in_or_app. left. left. reflexivity.
  - apply in_or_app. right. apply in_or_app. right. left. reflexivity.
Qed.

(** hrep after the store done = 0 at hp + 72: every footprint byte but the done field agrees *)
Lemma hrep_done0P : forall (m m' : mem) HA id g hp,
  ZtHrepP.hrep m HA id g -> HA id = Some hp -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (id, g)) ->
  (forall x, 0 <= x < 2^64 -> ~ (hp + 72 <= x < hp + 76) -> ZtHrepP.hfp HA id g x -> m' (wa x) = m (wa x)) ->
  rw_cells psegs m' (hp + 72) [C4 (Z_to_bv 64 0)] ->
  ZtHrepP.hrep m' HA id (gzh_set_done g 0).
Proof.
  intros m m' HA id g hp (I0 & (s & Es & GC) & B1 & B2 & B3) EH RA AG CD.
  assert (Ess : s = hp) by congruence. subst s.
  pose proof GC as (G0 & _ & GH & _).
  assert (BAG : forall k o, (k = 1 /\ o = gzh_extra g \/ k = 2 /\ o = gzh_name g \/ k = 3 /\ o = gzh_comment g) ->
                  ZtHrepP.obuf_cells0 m HA (ZtRepP.hkey id k) o -> ZtHrepP.obuf_cells0 m' HA (ZtRepP.hkey id k) o).
  { intros k o K B. pose proof B as B'. apply (obuf_cells0_agreeP m m' HA _ o B).
    intros p l Ep Eo x Hx. destruct o as [l'|]; [|discriminate]. injection Eo as <-.
    destruct B' as (p' & Ep' & _ & P0 & PH & _). assert (Epp : p' = p) by congruence. subst p'.
    pose proof (obuf_in_tail HA id g k (Some l') p l' Ep eq_refl K) as IT.
    pose proof (head_tail_apartP HA id g hp _ EH RA IT) as D. cbn [fst snd] in D.
    apply AG; [lia| lia| apply (hfp_tailP HA id g _ x IT); cbn [fst snd]; lia]. }
  unfold ZtHrepP.hrep. split; [exact I0|].
  split; [exists hp; split; [exact EH|]|].
  - apply (gzh_cells_done0P m m' HA id hp g GC); [|exact CD].
    intros x Hx. apply AG; [lia| lia| apply (hfp_structP HA id g hp x EH); lia].
  - unfold gzh_set_done. cbn [gzh_extra gzh_name gzh_comment].
    split; [apply (BAG 1); [left; split; reflexivity| exact B1]|].
    split; [apply (BAG 2); [right; left; split; reflexivity| exact B2]|].
    apply (BAG 3); [right; right; split; reflexivity| exact B3].
Qed.
