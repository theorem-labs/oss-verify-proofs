(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA2.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA2.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: only 65536 value bounds). EDITION 2, SUPERSEDES                                  (proof only):     , the 60-field sweep `do 60 (destruct k ..)`
   as four `do 15` sentences, the same tactic body (                  ). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): the body and the tail as one step on the
   representation, the ASan twin of        's                                from fill_window's entry (where the head
   pieces leave the walk) through A_sdbStmt.asdA_body and A_sdtStmt.asdA_tail / asdA_tail0 to the return, with
   ZdRepA's srep_defA_at of the model's tail state (sdf) in the post, through ZdSetDictBrA.sd_envA (the E1 view at the
   entry) and ZdSetDictA1.sd_post_srepA (the representation after). The kit here: the E1 scalars and the z_stream's
   fields after the tail's stores (dsl_tailA, zsl_tailA), and the transport of the shadow facts across a write set that
   misses the shadow band (outside_bandA, dsk_shA_munchA, slice_munchA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require SetDict6uD FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a SetDict6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdSetDictA1 ZdSetDictBrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_sdStmt A_sdtStmt A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_sdbF A_ckitF A_sdtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSetDictU2.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrA.d_static_l_desc.
#[local] Abbreviation SD := AddrA.d_static_d_desc.
#[local] Abbreviation SB := AddrA.d_static_bl_desc.
#[local] Abbreviation sdf := SetDict6uD.sdf.

(** a kit cell's address, rewritten to the form the goals use *)
Local Ltac fix_at H a := lazymatch type of H with rw_cells _ _ ?b _ => replace b with a in H by (cbn; lia) end.

(** ** munch as agreement, and the intervals of a write set *)

Fixpoint fr_of (W : list (Z * Z)) : MemRel.franges :=
  match W with [] => [] | (lo, hi) :: W' => (lo, hi - lo) :: fr_of W' end.

Lemma munch_agreeA : forall W (m m' : mem), munch W m m' -> MemRel.agree_out (fr_of W) m m'.
Proof.
  intros W m m' MU x Hx. apply MU. clear MU.
  induction W as [|[lo hi] W IH]; cbn [outside fr_of MemRel.in_franges] in *; [exact I|].
  split; [intros H; apply Hx; left; lia | apply IH; intros H; apply Hx; right; exact H].
Qed.

Lemma outside_appA : forall A B x, outside (A ++ B) x -> outside A x /\ outside B x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H; cbn [app outside] in *; [split; [exact I | exact H]|].
  destruct H as [H1 H2]. destruct (IH B x H2) as [H3 H4]. split; [split; [exact H1 | exact H3] | exact H4].
Qed.

Lemma outside_app_introA : forall A B x, outside A x -> outside B x -> outside (A ++ B) x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H1 H2; cbn [app outside] in *; [exact H2|].
  destruct H1 as [H1 H3]. split; [exact H1 | exact (IH B x H3 H2)].
Qed.

Lemma outside_inA : forall W x a b, outside W x -> In (a, b) W -> ~ (a <= x < b).
Proof.
  induction W as [|[lo hi] W IH]; intros x a b H Hin; [destruct Hin|].
  cbn [outside] in H. destruct H as [H1 H2]. destruct Hin as [E|Hin]; [injection E as <- <-; exact H1|].
  exact (IH x a b H2 Hin).
Qed.

Lemma in_franges_app_introA : forall (F G : MemRel.franges) x,
  MemRel.in_franges F x \/ MemRel.in_franges G x -> MemRel.in_franges (F ++ G) x.
Proof.
  induction F as [|[lo len] F IH]; intros G x H; cbn [app MemRel.in_franges] in *; [destruct H as [[]|H]; exact H|].
  destruct H as [[H|H]|H]; [left; exact H | right; apply IH; left; exact H | right; apply IH; right; exact H].
Qed.

Lemma in_franges_appA : forall (F G : MemRel.franges) x,
  MemRel.in_franges (F ++ G) x -> MemRel.in_franges F x \/ MemRel.in_franges G x.
Proof.
  induction F as [|[lo len] F IH]; intros G x H; cbn [app MemRel.in_franges] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH G x H) as [H'|H']; [left; right; exact H' | right; exact H'].
Qed.

(** ** the shadow band: a stream's intervals and the free stack miss it *)

Lemma outside_bandA : forall RNG (m : mem) L pv ds lo sp x,
  amem_rng pv 112 -> HIGHMEM_LO <= lo ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  SHB <= x < HIGHMEM_LO -> outside (ZdStmtA.strm_ivlsA L pv ds ++ [(lo, sp)]) x.
Proof.
  intros RNG m L pv ds lo sp x PVA LHM RB Hx.
  unfold ZdStmtA.strm_ivlsA. cbn [app outside]. split; [unfold amem_rng in PVA; lia|].
  apply outside_app_introA; [| cbn [outside]; split; [lia | exact I]].
  assert (HB : forall ids, (forall b, In b ids -> In b (LibRepA.def_blksA ds)) -> outside (ZdDeflRepA.blk_ivlsA L ids) x).
  { induction ids as [|b ids IH]; intros Hin; [exact I|]. unfold ZdDeflRepA.blk_ivlsA in *. cbn [flat_map].
    apply outside_app_introA; [| apply IH; intros b' Hb'; apply Hin; right; exact Hb'].
    destruct (L b) as [blk|] eqn:E; cbn [outside]; [|exact I]. split; [|exact I].
    intros Hxb. pose proof (RB b blk (Hin b (or_introl eq_refl)) E) as SL.
    destruct (SL (snd (fst blk)) (snd blk) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (AM & _) & _).
    unfold amem_rng in AM. lia. }
  exact (HB _ (fun b H => H)).
Qed.

(** the zero shadow of the state's six ranges, across a write set that misses the shadow band *)
Lemma dsk_shA_munchA : forall (m m' : mem) W ds ds' S p,
  ZdRepA.dsk_shA m ds S p -> munch W m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  ZdRepA.dsk_invA ds S p -> ZdRepA.dsizesA ds ->
  arr_len (ds_window ds') = arr_len (ds_window ds) -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_shA m' ds' S p.
Proof.
  intros m m' W ds ds' S p (H1 & H2 & H3 & H4 & H5 & H6) MU HW IV DZ LW LP LH LB.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & SAM & _ & _ & W47 & WAM & _ & _ & P47 & PAM
                  & _ & _ & H47 & HAM & _ & _ & B47 & BAM & _ & STA & _ & _).
  destruct DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & _ & DLW & DLP & DLH & DLB & _).
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB0 : 0 < ds_lit_bufsize ds) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *. rewrite LW, LP, LH, LB.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM, WAM, PAM, HAM, BAM, STA.
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H1 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H2 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H3 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H4 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H5 | exact MU]|].
  apply (A_u32.shz0_munch psegs W m m'); [lia | lia | lia | exact HW | exact H6 | exact MU].
Qed.

(** a slice's shadow facts across a write set that misses the shadow band and keeps writability *)
Lemma slice_munchA : forall RNG (m m' : mem) W A k,
  ZdStmtA.slice_okA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' W A k H MU WM HW P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (PB : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [exact (A_u32.shz_munch psegs W m m' P n ltac:(lia) ltac:(lia) H3 HW SZ MU)|].
  split; [| exact (conj RG WS)].
  split; [exact AM|]. split; [exact NB|]. exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [exact R4|]. unfold ShadowWrA.shw in *. exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** ** the tail's stores on the E1 scalars and on the z_stream's fields *)

Lemma dsl_tailA : forall (m1 m2 : mem) S p pv Y wr,
  dsl_scalars Segs6a.s6a_segs SL SD SB m1 S p Y ->
  munch [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m1 m2 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  rw_cells psegs m2 (S + 48) [C4 (Z_to_bv 64 wr)] ->
  rw_cells psegs m2 (S + 152) [C8 (Z_to_bv 64 (ds_strstart Y + ds_lookahead Y)); C4 (Z_to_bv 64 2)] ->
  rw_cells psegs m2 (S + 168) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 (ds_strstart Y + ds_lookahead Y));
                               C4 (Z_to_bv 64 (ds_match_start Y)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 2)] ->
  rw_cells psegs m2 (S + 5932) [C4 (Z_to_bv 64 (ds_lookahead Y))] ->
  dsl_scalars Segs6a.s6a_segs SL SD SB m2 S p (sdf Y wr).
Proof.
  intros m1 m2 S p pv Y wr H MU PS S0 SH C48 C152 C168 C5932.
  pose proof (munch_agreeA _ m1 m2 MU) as AG. cbn [fr_of] in AG.
  apply A_ckitF.rw_split1 in C152 as [C152 C160]. fix_at C160 (S + 160).
  apply A_ckitF.rw_split1 in C168 as [C168 C172]. fix_at C172 (S + 172).
  apply A_ckitF.rw_split1 in C172 as [C172 C176]. fix_at C176 (S + 176).
  apply A_ckitF.rw_split1 in C176 as [C176 C180]. fix_at C180 (S + 180).
  apply A_ckitF.rw_split1 in C180 as [C180 C184]. fix_at C184 (S + 184).
  apply ZdDeflRepA.rw4_cellA in C48. apply ZdDeflRepA.rw8_cellA in C152. apply ZdDeflRepA.rw4_cellA in C160.
  apply ZdDeflRepA.rw4_cellA in C168. apply ZdDeflRepA.rw4_cellA in C172. apply ZdDeflRepA.rw4_cellA in C176.
  apply ZdDeflRepA.rw4_cellA in C180. apply ZdDeflRepA.rw4_cellA in C184. apply ZdDeflRepA.rw4_cellA in C5932.
  unfold dsl_scalars in *.
  eapply ZdSetDictA1.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  (* zlib 1.4: the layout has 60 cells (slid at 5960 is the last; the tail does not write it) *)
  (*             (    , proof only): the 11-15 `do 60` sweep as 4 sentences of `do 15`, the same tactic body (one goal is left after each iteration) *)
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C160 | exact C168 | exact C172 | exact C176 | exact C180 | exact C184
                 | exact C5932
                 | apply (MemRel.cell_agree_out _ _ m1 m2 _ _ _ AG);
                   [ intros x Hx Hin; cbn [MemRel.in_franges] in Hin; cbn in Hx; clear - Hx Hin PS; lia
                   | clear - S0 SH; cbn; lia | clear - S0 SH; cbn; lia | exact C ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C160 | exact C168 | exact C172 | exact C176 | exact C180 | exact C184
                 | exact C5932
                 | apply (MemRel.cell_agree_out _ _ m1 m2 _ _ _ AG);
                   [ intros x Hx Hin; cbn [MemRel.in_franges] in Hin; cbn in Hx; clear - Hx Hin PS; lia
                   | clear - S0 SH; cbn; lia | clear - S0 SH; cbn; lia | exact C ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C160 | exact C168 | exact C172 | exact C176 | exact C180 | exact C184
                 | exact C5932
                 | apply (MemRel.cell_agree_out _ _ m1 m2 _ _ _ AG);
                   [ intros x Hx Hin; cbn [MemRel.in_franges] in Hin; cbn in Hx; clear - Hx Hin PS; lia
                   | clear - S0 SH; cbn; lia | clear - S0 SH; cbn; lia | exact C ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C48 | exact C152 | exact C160 | exact C168 | exact C172 | exact C176 | exact C180 | exact C184
                 | exact C5932
                 | apply (MemRel.cell_agree_out _ _ m1 m2 _ _ _ AG);
                   [ intros x Hx Hin; cbn [MemRel.in_franges] in Hin; cbn in Hx; clear - Hx Hin PS; lia
                   | clear - S0 SH; cbn; lia | clear - S0 SH; cbn; lia | exact C ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

Lemma zsl_tailA : forall (m1 m2 : mem) pv zp S st nxt avl F,
  zsl_scalars Segs6a.s6a_segs m1 pv zp S st -> MemRel.agree_out F m1 m2 -> MemRel.disj_franges F (pv + 12) 100 ->
  0 <= pv -> pv + 112 <= 2 ^ 64 ->
  rw_cells psegs m2 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] ->
  zsl_scalars Segs6a.s6a_segs m2 pv zp S (cset_avail_in (cset_next_in st (nxt - zp_in zp)) avl).
Proof.
  intros m1 m2 pv zp S st nxt avl F H AG DJ P0 P1 CPV.
  apply A_ckitF.rw_split1 in CPV as [CN CA]. fix_at CA (pv + 8). fix_at CN (pv + 0).
  apply ZdDeflRepA.rw8_cellA in CN. apply ZdDeflRepA.rw4_cellA in CA.
  unfold zsl_scalars in *.
  eapply ZdSetDictA1.fields_updA; [exact H | reflexivity |].
  intros k o wd v v' HL HV HV' C.
  do 14 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact CA
                 | match goal with |- MemRel.cell _ _ _ _ ?vv => replace vv with nxt by (clear; lia) end; exact CN
                 | apply (MemRel.cell_agree_out _ _ m1 m2 _ _ _ AG);
                   [ intros x Hx Hin; apply (DJ x); [cbn in Hx; clear - Hx; lia | exact Hin]
                   | clear - P0 P1; cbn; lia | clear - P0 P1; cbn; lia | exact C ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** ** the body and the tail on the representation *)

Section Body.
Context {rc : runConstT}.

(** zlib 1.4 (                 ): the frame is 304 bytes (A_sdStmt.asdA_fwframe, slot 80 = pv + 8) and the entry
    registers are A_sdbStmt.asdA_body's (s2 = S + 180, s7 = S + 5932, s9 = S + 48, s10 = the saved wrap [w],
    s11 = shadow (S + 48)).
    fill_window's entry with the head's frame (the saved next_in / avail_in, the saved wrap [w]) and the
    representation at the twin [X] (wrap 0, lookahead 0; the stream's cursors on the dictionary's tail [inb] at [inp])
    .. the return with a0 = Z_OK, gp / tp and the callee-saved registers kept, memory changed only in the stream's
    intervals and the free stack, and the representation at the model's tail state: sdf of
    setdict_outer (|inb| + 2) (fill_window) on the twin with the tail as its input (U's ZdSetDictU2.sd_body_evt) *)
Lemma sd_body_evtA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (inb : list Z) inp lo sp cap outp (Q : machine_state -> Prop) (nxt avl w : Z) (jA jB : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y3 y4 y5 y6 y7 a1 a2 a3 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 : word),
  asdA_geo sp lo pv S -> asdA_fp RNG sp pv S -> stk psegs m lo (sp - 304) -> mem_inv psegs m -> rt_cellsA m ->
  asdA_fwframe sp m jA (C8 (Z_to_bv 64 nxt)) (C8 (Z_to_bv 64 (shadow_of pv))) (C8 (Z_to_bv 64 avl))
    (C8 (Z_to_bv 64 (shadow_of (pv + 8)))) (C8 (Z_to_bv 64 (pv + 8))) jB (C8 (Z_to_bv 64 pv))
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  0 <= nxt < 2 ^ 64 -> -2 ^ 31 <= avl < 2 ^ 31 -> -2 <= w <= 2 ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr ->
  ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp cap -> bytes_at psegs m inp (Stdio.to_bytes inb) ->
  Ck6aStmt.ck_tabs_shz0 m -> lo + 4416 <= sp - 304 -> HIGHMEM_LO <= lo -> stk_shz0 psegs m (sp - 304) 4416 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN ->
  rng RNG (sp - 304 - 4416) 4416 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  0 < inp -> (inp + zlength inb <= lo \/ sp <= inp) ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m inp (Z.max 1 (zlength inb)) ->
  Forall (fun x => 0 <= x < 256) inb -> zlength inb < 2 ^ 32 ->
  ds_wrap X = 0 -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  FillWin6uA.BSI X -> ds_strstart X - ds_block_start X + zlength inb <= 2 ^ 62 ->
  let Y := setdict_outer (Z.to_nat (zlength inb + 2)) (fill_window (set_strm X (cstrm_of_call (mkZCall inb 0 z)))) in
  (forall (m' : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
     stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead X)) S p gh ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 304)) y3 y4 y5 y6 y7 (Z_to_bv 64 SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 S) a1 a2 a3 y14 y15 y16 y17 (Z_to_bv 64 (S + 180)) y19 y20 y21 y22
             (Z_to_bv 64 (S + 5932)) y24 (Z_to_bv 64 (S + 48)) (Z_to_bv 64 w) (Z_to_bv 64 (shadow_of (S + 48)))
             y28 y29 y30 y31)
        F (Z_to_bv 64 AddrA.f_fill_window) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh inb inp lo sp cap outp Q nxt avl w jA jB
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         y3 y4 y5 y6 y7 a1 a2 a3 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31
         GEO FP ST MI RTC FR NXR AVR WRg SA H0 CUR BI CKT SPL LHM SSH SAP RI RS RF RV RB I0 IL IAP RD DB DL W0 L0 PB HB
         BS RM Y K.
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  destruct (ZdSetDictBrA.sd_envA RNG za zf hdr m L HA pv z X S p gh inb inp lo sp cap outp SA H0 CUR BI MI RTC CKT ST
              SPL G16 LHM G3 SSH SAP RI RS RF RV RB I0 IL IAP RD DB DL W0 L0 PB HB BS RM)
    as (resv & ma & EMA & ENV).
  (* the representation's parts *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOR & ADR & DTR & _ & _ & _).
  pose proof DZ as DZ0. destruct DZ0 as (WB & HBr & EWS & _ & EHS & _ & EHSH & _ & EWIN & LW & LP & LH & _ & _).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                   & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  assert (WS9 : 512 <= ds_w_size X) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size X) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (HS : 0 <= ds_hash_shift X) by (rewrite EHSH; apply Z.div_pos; lia).
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in GW, W47, AP. rewrite LP in GP, P47, AP. rewrite LH in GH, H47, AP.
  change ZdRepA.DS_SIZE_A with 5968 in GS, S47, AP.
  cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AW as [AWP AW]. apply Forall_cons_iff in AW as [AWH AW].
  apply Forall_cons_iff in AW as [AWB _].
  apply Forall_cons_iff in AP' as [APH AP']. apply Forall_cons_iff in AP' as [APB _].
  apply Forall_cons_iff in AH as [AHB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWP, AWH, AWB, APH, APB, AHB.
  (* the blocks' intervals, and the pending buffer's side of the free stack *)
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S 5968 H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IW GW) as (lW & hW & IBW & LW1 & LW2 & _).
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IP GP) as (lP & hP & IBP & LP1 & LP2 & _).
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IH GH) as (lH & hH & IBH & LH1 & LH2 & _).
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
  set (Xe := ZdSetDictBrA.sd_XeA X gh inb cap z) in *.
  set (zp := ZdDeflRepA.zp_ofA inp outp resv za zf ma) in *.
  assert (EWZ : ds_w_size Xe = ds_w_size X) by reflexivity.
  assert (EHZ : ds_hash_size Xe = ds_hash_size X) by reflexivity.
  (* the saved wrap as a 64-bit word *)
  assert (EW : Z_to_bv 64 w = Z_to_bv 64 (w mod 2 ^ 64)).
  { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
    rewrite Z.mod_mod by lia. reflexivity. }
  rewrite EW.
  (* fill_window's entry .. the tail's entry *)
  apply (A_sdbF.asdA_body_ok RNG F fc sp lo pv S Q m p zp Xe ZdSetDictBrA.ROMA nxt avl (w mod 2 ^ 64) jA jB
           x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y3 y4 y5 y6 y7 a1 a2 a3 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31
           GEO FP ST MI RTC FR PS ENV ltac:(apply Z.mod_pos_bound; clear; lia)).
  intros m1 jA' jC z1 z5 z6 z7 z10 z11 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z25 z26 z27 z28 z29 z30 z31
         ST1 MI1 RT1 TF1 CPV1 C481 C1521 C1681 C59321 SZP1 SZS1 OUT Z10.
  destruct OUT as (ZT1 & AG1 & GR1 & ROM1 & SC1 & HW1 & HHW1 & LA1).
  set (Ye := asd_Y Xe) in *.
  pose proof (wf_sl _ _ _ HW1) as Vsl. pose proof (wf_ins _ _ _ HW1) as Vins. pose proof (wf_look _ _ _ HW1) as Vlook.
  pose proof (wf_wsr _ _ _ HW1) as Vwsr.
  assert (TF1' : asdA_tframe sp m1 jA' nxt avl pv S w jC x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
    by (unfold asdA_tframe in *; rewrite EW; exact TF1).
  (* the tail's continuation: the post on the representation *)
  assert (KT : forall (m2 : mem) (t0 b1 b2 b3 b4 b5 b6 b7 : word),
     munch [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m1 m2 ->
     wmono psegs m1 m2 -> mem_inv psegs m2 -> rt_cellsA m2 -> stk psegs m2 lo sp ->
     rw_cells psegs m2 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)] -> rw_cells psegs m2 (S + 48) [C4 (Z_to_bv 64 w)] ->
     rw_cells psegs m2 (S + 152) [C8 (Z_to_bv 64 (ds_strstart Ye + ds_lookahead Ye)); C4 (Z_to_bv 64 2)] ->
     rw_cells psegs m2 (S + 168) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 (ds_strstart Ye + ds_lookahead Ye));
                                  C4 (Z_to_bv 64 (ds_match_start Ye)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 2)] ->
     rw_cells psegs m2 (S + 5932) [C4 (Z_to_bv 64 (ds_lookahead Ye))] ->
     shz0 psegs m2 pv 112 -> shz0 psegs m2 S 5968 ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 z6 z7 x8 x9 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31) F (ret_pc x1) fc None m2 (seg_rom psegs))).
  { intros m2 t0 b1 b2 b3 b4 b5 b6 b7 MU2 WM2 MI2 RT2 ST2 CPV2 C482 C1522 C1682 C59322 _ _.
    set (WT := [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)]) in *.
    pose proof (munch_agreeA WT m1 m2 MU2) as AGT.
    (* memory: only the stream's intervals and the free stack change *)
    assert (MUW : munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m2).
    { intros xw Hx. apply outside_appA in Hx as [Hx1 Hx2].
      unfold ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
      pose proof (outside_inA _ _ _ _ Hbl IBS) as NS. pose proof (outside_inA _ _ _ _ Hbl IBW) as NW.
      pose proof (outside_inA _ _ _ _ Hbl IBP) as NP. pose proof (outside_inA _ _ _ _ Hbl IBH) as NH.
      rewrite (MU2 xw).
      2: { unfold WT. cbn [outside].
           repeat split; first [exact I | clear - Hpv; lia | clear - NS LS1 LS2; lia]. }
      apply AG1. unfold SetDict6aA.LFF, FillWin6aA.LF, FillWin6aA.FW_STK. cbn [MemRel.in_franges]. rewrite PS.
      intros Hin.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]]];
        [ clear - Hin Hst SPL | clear - Hin Hst SPL | clear - Hin Hst SPL
        | clear - Hin NS LS1 LS2 | clear - Hin NS LS1 LS2 | clear - Hin NS LS1 LS2 | clear - Hin NS LS1 LS2
        | clear - Hin NS LS1 LS2
        | clear - Hin NW LW1 LW2 EWZ | clear - Hin NP LP1 LP2 EWZ | clear - Hin NH LH1 LH2 EHZ
        | clear - Hin Hpv | clear - Hin Hpv ]; lia. }
    assert (WMm : wmono psegs m m2) by exact (wmono_trans psegs m m1 m2 (ShadowKitA.wmono_grow psegs m m1 GR1) WM2).
    apply (K m2 t0 z6 z7 b1 b2 b3 b4 b5 b6 b7 z28 z29 z30 z31 MUW WMm MI2 RT2 ST2).
    (* the model *)
    destruct (ZdSetDictU2.ye_rel X gh cap z inb HS) as (a2' & b2' & EYE & Ca & Cb).
    assert (EYE' : Ye = nm (avo (gzo Y gh) cap) a2' b2') by exact EYE.
    assert (KZ : kz Y = kz X) by (unfold Y; rewrite kz_outer, kz_fill_window, kz_set_strm; reflexivity).
    assert (SK : SKEEP (set_strm X (cstrm_of_call (mkZCall inb 0 z))) Y).
    { pose proof (fw_skeep (set_strm X (cstrm_of_call (mkZCall inb 0 z))) W0) as K0.
      pose proof K0 as (_ & _ & _ & _ & _ & _ & K7).
      eapply SKEEP_trans; [exact K0|]. apply sdo_skeep. rewrite K7. exact W0. }
    destruct SK as (SK1 & SK2 & SK3 & SK4 & _).
    assert (KPB : ds_pending_buf Y = ds_pending_buf X) by exact (f_equal ds_pending_buf KZ).
    (* the E1 facts after the tail *)
    destruct ZT1 as (DSC1 & DWA1 & DPA1 & DHA1 & ZSL1 & _).
    pose proof (wf_wl _ _ _ HW1) as VWe. pose proof (wf_pl _ _ _ HW1) as VPe. pose proof (wf_hl _ _ _ HW1) as VHe.
    rewrite EWZ in VWe, VPe. rewrite EHZ in VHe.
    pose proof (dsl_tailA m1 m2 S p pv Ye w DSC1 MU2 G13 ltac:(clear - G9; lia)
                  ltac:(clear - G11; unfold amem_rng, SHB, HIGHMEM_LO in G11; lia) C482 C1522 C1682 C59322) as DSC.
    assert (DWA : dsl_windowA Segs6a.s6a_segs m2 p Ye).
    { unfold dsl_windowA in *. rewrite VWe in *.
      eapply MemRel.cells_agree_out; [exact AGT | | clear; lia | clear - WIH; lia | clear - W47; lia | exact DWA1].
      intros x Hx Hin. unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin.
      clear - Hx Hin AVW ASW. lia. }
    assert (DPA : dsl_prevA Segs6a.s6a_segs m2 p Ye).
    { unfold dsl_prevA in *. rewrite VPe in *.
      eapply MemRel.cells_agree_out; [exact AGT | | clear; lia | clear - PIH; lia | clear - P47; lia | exact DPA1].
      intros x Hx Hin. unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin.
      clear - Hx Hin AVP ASP. lia. }
    assert (DHA : dsl_headA Segs6a.s6a_segs m2 p Ye).
    { unfold dsl_headA in *. rewrite VHe in *.
      eapply MemRel.cells_agree_out; [exact AGT | | clear; lia | clear - HIH; lia | clear - H47; lia | exact DHA1].
      intros x Hx Hin. unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin.
      clear - Hx Hin AVH ASH. lia. }
    rewrite PS in ZSL1.
    assert (DJ : MemRel.disj_franges (fr_of WT) (pv + 12) 100).
    { intros x Hx Hin. unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin. clear - Hx Hin G13. lia. }
    pose proof (zsl_tailA m1 m2 pv zp S (ds_strm Ye) nxt avl (fr_of WT) ZSL1 AGT DJ ltac:(clear - G5; lia)
                  ltac:(clear - G7; unfold amem_rng, SHB, HIGHMEM_LO in G7; lia) CPV2) as ZL.
    (* the write set, and the tree arrays and the pending buffer apart from it *)
    assert (AG : MemRel.agree_out (SetDict6aA.LFF S (sp - 304) p Xe ++ fr_of WT) m m2).
    { apply (MemRel.agree_out_trans _ m m1 m2).
      - eapply MemRel.agree_out_weaken; [exact AG1|]. intros x Hx. apply in_franges_app_introA. left. exact Hx.
      - eapply MemRel.agree_out_weaken; [exact AGT|]. intros x Hx. apply in_franges_app_introA. right. exact Hx. }
    assert (DA : MemRel.disj_franges (SetDict6aA.LFF S (sp - 304) p Xe ++ fr_of WT) (S + 212) 5669).
    { intros x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - unfold SetDict6aA.LFF, FillWin6aA.LF, FillWin6aA.FW_STK in Hin. cbn [MemRel.in_franges] in Hin.
        rewrite PS in Hin.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]]];
          [ clear - Hx Hin G12 SPL | clear - Hx Hin G12 SPL | clear - Hx Hin G12 SPL
          | clear - Hx Hin | clear - Hx Hin | clear - Hx Hin | clear - Hx Hin | clear - Hx Hin
          | clear - Hx Hin ASW EWZ | clear - Hx Hin ASP EWZ | clear - Hx Hin ASH EHZ
          | clear - Hx Hin G13 | clear - Hx Hin G13 ]; lia.
      - unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]];
          [ clear - Hx Hin G13 | clear - Hx Hin | clear - Hx Hin | clear - Hx Hin | clear - Hx Hin ]; lia. }
    assert (DP : MemRel.disj_franges (SetDict6aA.LFF S (sp - 304) p Xe ++ fr_of WT) (p_pending_buf p)
                   (arr_len (ds_pending_buf X))).
    { intros x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - unfold SetDict6aA.LFF, FillWin6aA.LF, FillWin6aA.FW_STK in Hin. cbn [MemRel.in_franges] in Hin.
        rewrite PS in Hin.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]]]];
          [ clear - Hx Hin KB SPL | clear - Hx Hin KB SPL | clear - Hx Hin KB SPL
          | clear - Hx Hin ASB | clear - Hx Hin ASB | clear - Hx Hin ASB | clear - Hx Hin ASB | clear - Hx Hin ASB
          | clear - Hx Hin AWB EWZ | clear - Hx Hin APB EWZ | clear - Hx Hin AHB EHZ
          | clear - Hx Hin AVB | clear - Hx Hin AVB ]; lia.
      - unfold WT in Hin. cbn [fr_of MemRel.in_franges] in Hin.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]];
          [ clear - Hx Hin AVB | clear - Hx Hin ASB | clear - Hx Hin ASB | clear - Hx Hin ASB
          | clear - Hx Hin ASB ]; lia. }
    (* the shadow of the result *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) x)
      by (intros x Hx; exact (outside_bandA RNG m L pv X lo sp x G7 LHM RB Hx)).
    rewrite EYE' in DSC, DWA, DPA, DHA, ZL, HW1, HHW1.
    pose proof (wf_wl _ _ _ HW1) as VWY. pose proof (wf_pl _ _ _ HW1) as VPY. pose proof (wf_hl _ _ _ HW1) as VHY.
    change (arr_len (ds_window Y) = 2 * ds_w_size X) in VWY. change (arr_len (ds_prev Y) = ds_w_size X) in VPY.
    change (arr_len (ds_head Y) = ds_hash_size X) in VHY.
    pose proof (dsk_shA_munchA m m2 _ X (set_gzhead (sdf Y w) gh) S p SH MUW BAND DI DZ
                  ltac:(change (arr_len (ds_window Y) = arr_len (ds_window X)); rewrite LW; exact VWY)
                  ltac:(change (arr_len (ds_prev Y) = arr_len (ds_prev X)); rewrite LP; exact VPY)
                  ltac:(change (arr_len (ds_head Y) = arr_len (ds_head X)); rewrite LH; exact VHY)
                  ltac:(change (arr_len (ds_pending_buf Y) = arr_len (ds_pending_buf X)); rewrite KPB; reflexivity))
      as SH'.
    change (0 <= ds_high_water Y <= 2 * ds_w_size X) in HHW1.
    exact (ZdSetDictA1.sd_post_srepA za zf hdr m m2 L HA pv z X S p gh _ Y a2' b2' cap w w _ inp outp resv ma
             SA WMm AG DA DP DSC DWA DPA DHA ZL eq_refl HW1 (proj2 HHW1) Ca Cb eq_refl WRg KZ
             ltac:(rewrite SK4; exact EMA) ltac:(rewrite SK2; exact TOR) ltac:(rewrite SK1; exact ADR)
             ltac:(rewrite SK3; exact DTR) SH'). }
  (* the tail *)
  unfold asd_exit. destruct (3 <=? ds_lookahead (fill_window Xe)) eqn:E3.
  - rewrite (Z10 (proj1 (Z.leb_le _ _) E3)).
    apply (A_sdtF.asdA_tail_ok RNG F fc sp lo pv S Q m1 nxt avl w (ds_lookahead Ye) (ds_strstart Ye)
             (ds_block_start Ye) (ds_match_length Ye) (ds_match_available Ye) (ds_match_start Ye) (ds_prev_length Ye)
             (ds_insert Ye) (ds_wrap Ye) (zp_in zp + cs_next_in (ds_strm Ye)) (cs_avail_in (ds_strm Ye)) jA' jC
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             z1 y3 y4 z5 z6 z7 z1 z11 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z25 z26 z27 z28 z29 z30 z31
             GEO FP ST1 MI1 RT1 TF1' CPV1 C481 C1521 C1681 C59321 SZP1 SZS1 NXR AVR ltac:(clear - WRg; lia)
             ltac:(clear - Vlook Vsl Vwsr Vins; lia) ltac:(clear - Vlook Vsl Vwsr Vins; lia)
             ltac:(clear - Vlook Vsl Vwsr Vins; lia)).
    exact KT.
  - apply (A_sdtF.asdA_tail0_ok RNG F fc sp lo pv S Q m1 nxt avl w (ds_lookahead Ye) (ds_strstart Ye)
             (ds_block_start Ye) (ds_match_length Ye) (ds_match_available Ye) (ds_match_start Ye) (ds_prev_length Ye)
             (ds_insert Ye) (ds_wrap Ye) (zp_in zp + cs_next_in (ds_strm Ye)) (cs_avail_in (ds_strm Ye)) jA' jC
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             z1 y3 y4 z5 z6 z7 z1 z10 z11 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z25 z26 z27 z28 z29 z30 z31
             GEO FP ST1 MI1 RT1 TF1' CPV1 C481 C1521 C1681 C59321 SZP1 SZS1 NXR AVR ltac:(clear - WRg; lia)
             ltac:(clear - Vlook Vsl Vwsr Vins; lia) ltac:(clear - Vlook Vsl Vwsr Vins; lia)
             ltac:(clear - Vlook Vsl Vwsr Vins; lia)).
    exact KT.
Qed.

End Body.
